//! Parallel local filesystem scanner.
//!
//! A small pool of worker threads pulls directories from a shared BFS queue,
//! lists them with one `lstat` per entry and inserts the result into the shared
//! tree under a short write lock. BFS order makes the sunburst "grow" from the
//! center while the scan is running.

use super::{platform, Progress, ScanHandle, ScanLimits, SharedTree};
use crate::tree::{FileStamp, Kind, Source, Tree, F_DENIED, F_DONE, F_EXPANDABLE, NONE};
use std::collections::{HashMap, HashSet, VecDeque};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::{Arc, Condvar, Mutex, RwLock};

const TOP: usize = 100;

pub const SMALL_FILES_NAME: &str = "\u{2026}";

struct Ctx {
    allowed_devs: Vec<u64>,
    skip: Vec<PathBuf>,
    hardlinks: Mutex<HashSet<(u64, u64)>>,
    /// APFS clones already counted, as (device, clone id).
    #[cfg_attr(not(target_os = "macos"), allow(dead_code))]
    clones: Mutex<HashSet<(u64, u64)>>,
    limits: ScanLimits,
    progress: Arc<Progress>,
}

#[derive(Default)]
struct Listing {
    dirs: Vec<(String, u64)>,
    mounts: Vec<String>,
    visible: Vec<(OsString, u64)>,
    files: Vec<(OsString, u64)>,
    small_size: u64,
    small_count: u32,
    denied: bool,
}

// Split off the largest entries without sorting the whole directory.
fn take_largest(files: &mut Vec<(OsString, u64)>, limit: usize, min_size: u64) -> Vec<(OsString, u64)> {
    let order = |a: &(OsString, u64), b: &(OsString, u64)| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0));
    let keep = if min_size == 0 { limit.min(files.len()) } else { files.iter().filter(|f| f.1 >= min_size).take(limit).count() };
    let mut selected = split_largest(files, keep, order);
    // Only re-partition if a chosen name cannot be represented in the tree.
    if selected.iter().any(|f| f.0.to_str().is_none()) {
        files.append(&mut selected);
        let keep = files.iter().filter(|f| f.1 >= min_size && f.0.to_str().is_some()).take(limit).count();
        selected = split_largest(files, keep, |a, b| {
            a.0.to_str().is_some().cmp(&b.0.to_str().is_some()).then_with(|| order(a, b))
        });
    }
    selected
}

fn split_largest(files: &mut Vec<(OsString, u64)>, limit: usize, cmp: impl FnMut(&(OsString, u64), &(OsString, u64)) -> std::cmp::Ordering) -> Vec<(OsString, u64)> {
    if limit >= files.len() { return std::mem::take(files); }
    if limit == 0 { return Vec::new(); }
    let split = files.len() - limit;
    files.select_nth_unstable_by(split, cmp);
    files.split_off(split)
}

impl Listing {
    // Match existing files before discarding names outside the ranking.
    fn compact(&mut self, visible: usize) {
        self.small_count = self.files.len() as u32;
        self.small_size = self.files.iter().map(|f| f.1).sum();
        // Visible files already occupy the first places in this folder.
        let limit = if cfg!(any(feature = "gui", test)) { TOP.saturating_sub(visible) } else { 0 };
        self.files = take_largest(&mut self.files, limit, 0);
    }

    fn insert_entries(self, t: &mut Tree, dir: u32, expandable: bool) {
        for name in self.mounts { t.add_child(dir, &name, Kind::Mount, 0, 0); }
        let count = self.visible.len() as u32 + self.small_count;
        let mut bytes = self.small_size;
        for (name, size) in self.visible {
            t.add_child(dir, name.to_str().unwrap(), Kind::File, size, 1);
            bytes += size;
        }
        if self.small_count > 0 {
            let id = t.add_child(dir, SMALL_FILES_NAME, Kind::SmallFiles, self.small_size, self.small_count);
            if expandable { t.get_mut(id).flags |= F_EXPANDABLE; }
            let mut folded = Vec::with_capacity(self.files.len());
            folded.extend(self.files.into_iter().filter(|f| f.1 > 0)
                .map(|(name, size)| (name.into_string().unwrap().into_boxed_str(), size)));
            if !folded.is_empty() { t.folded.insert(id, folded); }
        }
        if count > 0 { t.add_size(dir, bytes as i64, count as i64); }
    }
}

fn list_dir(path: &Path, ctx: &Ctx, existing: Option<&HashSet<String>>) -> Listing {
    let mut out = Listing::default();
    let mut files: Vec<(OsString, u64)> = Vec::new();
    let mut nfiles = 0u64;
    let mut bytes = 0u64;
    #[cfg(target_os = "macos")]
    let bulk_ok = std::env::var_os("SQD_NO_BULK").is_none() && gather_bulk(path, ctx, &mut out, &mut files, &mut nfiles, &mut bytes);
    #[cfg(not(target_os = "macos"))]
    let bulk_ok = false;
    if !bulk_ok && !gather_std(path, ctx, &mut out, &mut files, &mut nfiles, &mut bytes) {
        out.denied = true;
        ctx.progress.errors.fetch_add(1, Ordering::Relaxed);
        return out;
    }
    ctx.progress.files.fetch_add(nfiles, Ordering::Relaxed);
    ctx.progress.bytes.fetch_add(bytes, Ordering::Relaxed);

    let limits = if let Some(names) = existing {
        out.mounts.clear();
        files.retain(|(name, _)| !name.to_str().is_some_and(|n| names.contains(n)));
        ScanLimits { keep_min: 1, max_files_per_dir: 5000 }
    } else { ctx.limits };
    out.visible = take_largest(&mut files, limits.max_files_per_dir, limits.keep_min);
    out.files = files;
    out
}

#[cfg(target_os = "macos")]
fn gather_bulk(path: &Path, ctx: &Ctx, out: &mut Listing, files: &mut Vec<(OsString, u64)>, nfiles: &mut u64, bytes: &mut u64) -> bool {
    use platform::RawKind;
    let Ok(entries) = platform::list_bulk(path) else { return false };
    for e in entries {
        match e.kind {
            RawKind::Link | RawKind::Other => {}
            RawKind::MountPoint => out.mounts.push(e.name),
            RawKind::Dir => {
                if !ctx.skip.is_empty() && ctx.skip.iter().any(|s| s == &path.join(&e.name)) {
                    continue;
                }
                if !ctx.allowed_devs.is_empty() && !ctx.allowed_devs.contains(&e.dev) {
                    out.mounts.push(e.name);
                } else {
                    out.dirs.push((e.name, 0));
                }
            }
            RawKind::File => {
                let mut alloc = e.alloc;
                if e.nlink > 1 && !ctx.hardlinks.lock().unwrap().insert((e.dev, e.ino)) {
                    alloc = 0;
                } else if let Some(id) = e.clone {
                    // clones share their blocks: the space is used once,
                    // and counted on the first one met
                    if !ctx.clones.lock().unwrap().insert((e.dev, id)) {
                        alloc = 0;
                    }
                }
                *nfiles += 1;
                *bytes += alloc;
                files.push((OsString::from(e.name), alloc));
            }
        }
    }
    true
}

/// Dataless cloud folders (macOS File Provider) or offline/recall-on-access
/// folders (Windows Cloud Files) are not descended into.
#[allow(unused_variables)]
fn is_cloud_placeholder_dir(md: &std::fs::Metadata) -> bool {
    #[cfg(target_os = "macos")]
    {
        platform::is_dataless(md)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        md.file_attributes() & (0x1000 | 0x400000) != 0
    }
    #[cfg(not(any(target_os = "macos", windows)))]
    {
        false
    }
}

fn gather_std(path: &Path, ctx: &Ctx, out: &mut Listing, files: &mut Vec<(OsString, u64)>, nfiles: &mut u64, bytes: &mut u64) -> bool {
    let Ok(rd) = std::fs::read_dir(path) else { return false };
    for entry in rd {
        let Ok(entry) = entry else {
            ctx.progress.errors.fetch_add(1, Ordering::Relaxed);
            continue;
        };
        let Ok(ft) = entry.file_type() else { continue };
        if ft.is_symlink() {
            // Never follow links/junctions: they would double count or loop.
            continue;
        }
        let md = match entry.metadata() {
            Ok(m) => m,
            Err(_) => {
                ctx.progress.errors.fetch_add(1, Ordering::Relaxed);
                continue;
            }
        };
        let epath = entry.path();
        let info = platform::info(&md, &epath);
        if ft.is_dir() {
            if is_cloud_placeholder_dir(&md) {
                continue;
            }
            if ctx.skip.iter().any(|s| s == &epath) {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if !ctx.allowed_devs.is_empty() && cfg!(unix) && !ctx.allowed_devs.contains(&info.dev) {
                out.mounts.push(name);
            } else {
                out.dirs.push((name, info.alloc));
                *bytes += info.alloc;
            }
        } else {
            let mut alloc = info.alloc;
            if let Some(key) = info.hardlink {
                if !ctx.hardlinks.lock().unwrap().insert(key) {
                    alloc = 0; // already counted through another link
                }
            }
            *nfiles += 1;
            *bytes += alloc;
            files.push((entry.file_name(), alloc));
        }
    }
    true
}

fn insert_listing(tree: &mut Tree, node: u32, mut l: Listing) -> Vec<(u32, String)> {
    let mut new_dirs = Vec::with_capacity(l.dirs.len());
    let mut total = 0u64;
    for (name, own) in l.dirs.drain(..) {
        let id = tree.add_child(node, &name, Kind::Dir, own, 0);
        total += own;
        new_dirs.push((id, name));
    }
    if total > 0 { tree.add_size(node, total as i64, 0); }
    let n = tree.get_mut(node);
    n.flags |= F_DONE;
    if l.denied {
        n.flags |= F_DENIED;
    }
    l.insert_entries(tree, node, true);
    new_dirs
}

struct Queue {
    state: Mutex<(VecDeque<(u32, PathBuf)>, usize)>,
    cv: Condvar,
}

fn worker(tree: &SharedTree, q: &Queue, ctx: &Ctx) {
    loop {
        let (node, path) = {
            let mut st = q.state.lock().unwrap();
            loop {
                if ctx.progress.cancelled() {
                    q.cv.notify_all();
                    return;
                }
                if let Some(j) = st.0.pop_front() {
                    st.1 += 1;
                    break j;
                }
                if st.1 == 0 {
                    q.cv.notify_all();
                    return;
                }
                st = q.cv.wait(st).unwrap();
            }
        };
        let wid = std::thread::current().id().as_u64_compat();
        ctx.progress.inflight.lock().unwrap().push((wid, path.to_string_lossy().into_owned(), std::time::Instant::now()));
        // A bug in one directory must never hang the whole scan.
        let mut listing = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| list_dir(&path, ctx, None))).unwrap_or_else(|_| Listing { denied: true, ..Default::default() });
        listing.compact(listing.visible.len());
        ctx.progress.dirs.fetch_add(1, Ordering::Relaxed);
        ctx.progress.inflight.lock().unwrap().retain(|e| e.0 != wid);
        let new_dirs = {
            let mut t = tree.write().unwrap();
            if !t.is_alive(node) {
                Vec::new()
            } else {
                insert_listing(&mut t, node, listing)
            }
        };
        let mut st = q.state.lock().unwrap();
        for (id, name) in new_dirs {
            st.0.push_back((id, path.join(name)));
        }
        st.1 -= 1;
        drop(st);
        q.cv.notify_all();
    }
}

trait ThreadIdExt {
    fn as_u64_compat(&self) -> usize;
}
impl ThreadIdExt for std::thread::ThreadId {
    fn as_u64_compat(&self) -> usize {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut h);
        h.finish() as usize
    }
}

pub fn thread_count() -> usize {
    if let Some(n) = std::env::var("SQD_THREADS").ok().and_then(|s| s.parse().ok()) {
        return n;
    }
    std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).clamp(4, 8)
}

/// Scans `root` into `tree` (whose root node must represent `root`). Blocks.
pub fn run(tree: SharedTree, root: &Path, progress: Arc<Progress>, limits: ScanLimits, threads: usize) {
    let ctx = Ctx {
        allowed_devs: platform::allowed_devices(root),
        skip: platform::skip_paths(root),
        hardlinks: Mutex::new(HashSet::new()),
        clones: Mutex::new(HashSet::new()),
        limits,
        progress: progress.clone(),
    };
    // The root directory itself.
    let root_id = tree.read().unwrap().root;
    let q = Queue { state: Mutex::new((VecDeque::from([(root_id, root.to_path_buf())]), 0)), cv: Condvar::new() };
    std::thread::scope(|s| {
        for _ in 0..threads.max(1) {
            s.spawn(|| worker(&tree, &q, &ctx));
        }
    });
}

/// Starts an asynchronous scan of a local path.
pub fn start(root: PathBuf, display_name: String) -> ScanHandle {
    let progress = Arc::new(Progress::default());
    let root_str = root.to_string_lossy().into_owned();
    let tree = Arc::new(RwLock::new(Tree::new(&root_str, &display_name, Source::Local)));
    let (t, p) = (tree.clone(), progress.clone());
    std::thread::Builder::new()
        .name("scan".into())
        .spawn(move || {
            let volume_root = platform::is_volume_root(&root);
            let space = platform::volume_space(&root);
            let mut limits = ScanLimits::default();
            if let (true, Some((total, avail))) = (volume_root, space) {
                let used = total.saturating_sub(avail);
                p.expected.store(used, Ordering::Relaxed);
                limits = ScanLimits::for_expected(used);
            }
            p.set_status("Scanning");
            let started = std::time::Instant::now();
            run(t.clone(), &root, p.clone(), limits, thread_count());
            if !p.cancelled() && volume_root {
                if let Some((total, avail)) = space {
                    // Whatever the volume reports as used but we could not see.
                    let used = total.saturating_sub(avail);
                    let mut tr = t.write().unwrap();
                    let seen = tr.get(tr.root).size;
                    if used > seen {
                        tr.add_hidden(used - seen, platform::hidden_parts(&root));
                    }
                }
            }
            p.set_status(format!("Scanned in {:.1}s", started.elapsed().as_secs_f32()));
            p.done.store(true, Ordering::Relaxed);
        })
        .expect("spawn scan thread");
    ScanHandle { tree, progress }
}

/// Synchronous scan into a fresh tree (used for incremental refreshes and the agent).
pub fn scan_blocking(root: &Path, limits: ScanLimits, progress: Arc<Progress>) -> Tree {
    let name = root.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| root.to_string_lossy().into_owned());
    let tree = Arc::new(RwLock::new(Tree::new(&root.to_string_lossy(), &name, Source::Local)));
    run(tree.clone(), root, progress, limits, thread_count().min(6));
    Arc::try_unwrap(tree).ok().expect("tree still shared").into_inner().unwrap()
}

fn quiet_ctx(root: &Path) -> Ctx {
    Ctx {
        allowed_devs: platform::allowed_devices(root),
        skip: Vec::new(),
        hardlinks: Mutex::new(HashSet::new()),
        clones: Mutex::new(HashSet::new()),
        limits: ScanLimits::default(),
        progress: Arc::new(Progress::default()),
    }
}

pub struct Largest {
    pub node: u32,
    pub version: u64,
    pub rows: Vec<RankedFile>,
}

pub struct RankedFile {
    pub node: u32,   // file or its SmallFiles group
    pub branch: u32, // direct child of the active folder, for chart colour
    pub path: PathBuf,
    pub size: u64,
}

impl Largest {
    pub fn new(t: &Tree, node: u32) -> Self {
        use std::cmp::Reverse;
        // Name and parent break ties even when a file leaves its group.
        let mut top: Vec<(Reverse<u64>, &str, u32, u32, u32)> = Vec::with_capacity(TOP + 1);
        let mut stack = vec![(node, NONE)];
        while let Some((dir, branch)) = stack.pop() {
            for id in t.children(dir) {
                let n = t.get(id);
                if n.size == 0 || (top.len() == TOP && Reverse(n.size) > top[TOP - 1].0) { continue; }
                let branch = if dir == node { id } else { branch };
                let mut offer = |name, size| {
                    let key = (Reverse(size), name, dir, id, branch);
                    if top.len() == TOP && key >= top[TOP - 1] { return; }
                    top.insert(top.partition_point(|r| r < &key), key);
                    top.truncate(TOP);
                };
                match n.kind {
                    Kind::Dir => stack.push((id, branch)),
                    Kind::File => offer(n.name.as_ref(), n.size),
                    Kind::SmallFiles => {
                        for (name, size) in t.folded.get(&id).into_iter().flatten() {
                            offer(name.as_ref(), *size);
                        }
                    }
                    _ => {}
                }
            }
        }
        let rows = top.into_iter().map(|(Reverse(size), name, dir, node, branch)| {
            RankedFile { node, branch, path: t.path_buf(dir).join(name), size }
        }).collect();
        Self { node, version: t.version, rows }
    }
}

/// Deleting a ranked file may bring a previously omitted file into the top.
pub fn refill_after_delete(t: &Tree, id: u32) -> Option<u32> {
    if !t.is_alive(id) || t.get(id).kind != Kind::File { return None; }
    let dir = t.get(id).parent;
    let group = t.children(dir).find(|&c| t.get(c).kind == Kind::SmallFiles)?;
    let count = t.folded.get(&group).map_or(0, Vec::len);
    (count < TOP && count < t.get(group).files as usize).then_some(dir)
}

impl RankedFile {
    /// Split out just the chosen file without changing the directory totals.
    pub fn resolve(&self, tree: &SharedTree) -> Option<u32> {
        let (stamp, md) = FileStamp::inspect(&self.path)?;
        if platform::info(&md, &self.path).alloc != self.size {
            return None;
        }
        let mut t = tree.write().unwrap();
        if !t.is_alive(self.node) { return None; }
        let n = t.get(self.node);
        if n.kind == Kind::File {
            if n.size != self.size || t.path_buf(self.node) != self.path
                || t.pinned.get(&self.node).is_some_and(|old| *old != stamp) { return None; }
            t.pinned.insert(self.node, stamp);
            return Some(self.node);
        }
        let parent = n.parent;
        let name = self.path.file_name()?.to_str()?;
        let files = t.folded.get_mut(&self.node)?;
        let index = files.iter().position(|(n, size)| n.as_ref() == name && *size == self.size)?;
        files.swap_remove(index);
        let group = t.get_mut(self.node);
        group.size -= self.size;
        group.files -= 1;
        if group.files == 0 { t.remove(self.node); }
        let id = t.add_child(parent, name, Kind::File, self.size, 1);
        t.pinned.insert(id, stamp);
        Some(id)
    }
}

/// Replaces a "small files" aggregate with the actual files of its directory.
pub fn expand_small(tree: &SharedTree, small: u32) -> bool {
    let (dir, path, existing, count) = {
        let t = tree.read().unwrap();
        if !t.is_alive(small) || t.get(small).kind != Kind::SmallFiles || !t.source.is_local() {
            return false;
        }
        let dir = t.get(small).parent;
        let names = t.children(dir).map(|c| t.get(c)).filter(|n| n.kind == Kind::File).map(|n| n.name.to_string()).collect();
        (dir, t.path_buf(dir), names, t.get(small).files)
    };
    let mut listing = list_dir(&path, &quiet_ctx(&path), Some(&existing));
    listing.compact(listing.visible.len());
    let mut t = tree.write().unwrap();
    if listing.denied || !t.is_alive(small) || t.get(small).files != count {
        return false;
    }
    t.remove(small);
    listing.insert_entries(&mut t, dir, false);
    true
}

/// Re-lists a directory after a filesystem change and patches the tree.
/// Sub-directories that still exist are kept as they are; new ones are scanned.
pub fn refresh_dir(tree: &SharedTree, dir: u32) {
    let (path, mut old_dirs) = {
        let t = tree.read().unwrap();
        if !t.is_alive(dir) || t.get(dir).kind != Kind::Dir { return; }
        let known: HashMap<_, _> = t.children(dir).filter(|&id| t.get(id).kind == Kind::Dir)
            .map(|id| (t.get(id).name.clone(), id)).collect();
        (t.path_buf(dir), known)
    };
    if matches!(path.try_exists(), Ok(false)) {
        tree.write().unwrap().remove(dir);
        return;
    }
    let mut listing = list_dir(&path, &quiet_ctx(&path), None);
    if listing.denied { return; }
    // Scan newly created sub-directories outside the lock.
    let mut new_trees = Vec::new();
    for (name, _) in listing.dirs.drain(..) {
        if old_dirs.remove(name.as_str()).is_none() {
            let sub = scan_blocking(&path.join(&name), ScanLimits::default(), Arc::default());
            new_trees.push((name, sub));
        }
    }
    let mut t = tree.write().unwrap();
    if !t.is_alive(dir) {
        return;
    }
    // Keep normal visible files and explicitly selected files, not every former top entry.
    let mut removed: Vec<_> = old_dirs.into_values().collect();
    let mut files = HashMap::new();
    for id in t.children(dir) {
        let n = t.get(id);
        match n.kind {
            Kind::File => { files.insert(n.name.as_ref(), id); }
            Kind::SmallFiles | Kind::Mount | Kind::Link => removed.push(id),
            Kind::Dir | Kind::Hidden => {}
        }
    }
    let mut is_new = |(name, size): &(OsString, u64), visible| {
        let Some(id) = name.to_str().and_then(|n| files.remove(n)) else { return true };
        let keep = match t.pinned.get(&id) {
            Some(stamp) => FileStamp::read(&path.join(name)) == Some(*stamp),
            None => visible,
        };
        if keep && t.get(id).size == *size { return false; }
        removed.push(id);
        true
    };
    let visible = listing.visible.len();
    listing.visible.retain(|f| is_new(f, true));
    listing.files.retain(|f| is_new(f, false));
    listing.compact(visible);
    removed.extend(files.into_values());
    for id in removed { t.remove(id); }
    listing.insert_entries(&mut t, dir, true);
    for (name, sub) in new_trees {
        t.graft(dir, &sub, &name);
    }
}

/// Scans a directory again from scratch, sub-directories included, and swaps
/// its content in the tree. The node keeps its id, so views on it stay put.
/// `progress` is marked done at the end; if it was cancelled, the tree is left as it was.
pub fn rescan_dir(tree: &SharedTree, dir: u32, progress: Arc<Progress>) {
    swap_in_rescan(tree, dir, &progress);
    progress.done.store(true, Ordering::Relaxed);
}

fn swap_in_rescan(tree: &SharedTree, dir: u32, progress: &Arc<Progress>) {
    let path = {
        let t = tree.read().unwrap();
        if !t.is_alive(dir) || t.get(dir).kind != Kind::Dir {
            return;
        }
        t.path_buf(dir)
    };
    if !path.exists() {
        tree.write().unwrap().remove(dir);
        return;
    }
    let sub = scan_blocking(&path, ScanLimits::default(), progress.clone());
    if progress.cancelled() {
        return;
    }
    let mut t = tree.write().unwrap();
    if !t.is_alive(dir) {
        return;
    }
    let children: Vec<u32> = t.children(dir).filter(|c| t.get(*c).kind != Kind::Hidden).collect();
    for c in children {
        t.remove(c);
    }
    for c in sub.children(sub.root) {
        t.graft_node(dir, &sub, c, &sub.get(c).name);
    }
    t.get_mut(dir).flags = sub.get(sub.root).flags;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn largest_files_survive_aggregation() {
        let base = std::env::temp_dir().join(format!("sqd-test-largest-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("nested")).unwrap();
        fs::create_dir_all(base.join("other/deeper")).unwrap();
        let small = base.join("other/deeper/small.txt");
        fs::write(&small, vec![1; 4096]).unwrap();
        for i in 0..105 {
            fs::write(base.join(i.to_string()), vec![1; 131_072]).unwrap();
        }
        let big = base.join("nested/big.bin");
        fs::write(&big, vec![1; 524_288]).unwrap();
        let limits = ScanLimits::default();
        let mut t = scan_blocking(&base, limits, Arc::default());
        let group = t.find_child(t.root, SMALL_FILES_NAME).unwrap();
        assert_eq!(t.folded[&group].len(), TOP - limits.max_files_per_dir);
        let top = Largest::new(&t, t.root).rows;
        assert_eq!(top.len(), TOP);
        assert_eq!(top[0].path, big);
        assert!(top.windows(2).all(|pair| pair[0].size >= pair[1].size));

        let folder = t.find_child(t.root, "other").unwrap();
        let local = Largest::new(&t, folder).rows;
        assert_eq!(local.len(), 1);
        assert_eq!(local[0].path, small);
        assert_eq!(local[0].branch, t.find_child(folder, "deeper").unwrap());
        // Removing the highest file must promote the next candidate.
        let nested = t.find_child(t.root, "nested").unwrap();
        t.remove(nested);
        let remaining = Largest::new(&t, t.root);
        assert_eq!(remaining.rows.len(), TOP);
        assert!(remaining.rows.iter().all(|r| r.path != big));
        let tree = Arc::new(RwLock::new(t));
        let row = remaining.rows.iter().find(|r| r.node == group).unwrap();
        let added = base.join("added.bin");
        fs::write(&added, vec![1; 131_072]).unwrap();
        assert!(RankedFile { path: added, ..*row }.resolve(&tree).is_none());
        let id = row.resolve(&tree).unwrap();
        assert_eq!(refill_after_delete(&tree.read().unwrap(), id), Some(0));
        assert!(expand_small(&tree, group));
        assert_eq!(tree.read().unwrap().get(0).files, 107);
        fs::remove_dir_all(base).unwrap();
    }

    #[test]
    fn refresh_keeps_the_visible_file_limit() {
        let base = std::env::temp_dir().join(format!("sqd-test-visible-limit-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let limit = ScanLimits::default().max_files_per_dir;
        for i in 0..limit { fs::write(base.join(format!("old-{i}")), vec![1; 65_536]).unwrap(); }
        let tree = Arc::new(RwLock::new(scan_blocking(&base, ScanLimits::default(), Arc::default())));
        for batch in 1..=3 {
            for i in 0..limit { fs::write(base.join(format!("{batch}-{i}")), vec![1; (batch+1)*65_536]).unwrap(); }
            refresh_dir(&tree, 0);
            let t = tree.read().unwrap();
            assert_eq!(t.children(0).filter(|id| t.get(*id).kind == Kind::File).count(), limit);
            assert_eq!(t.get(0).files as usize, (batch+1)*limit);
            assert_eq!(Largest::new(&t, 0).rows.len(), TOP.min((batch+1)*limit));
        }
        fs::remove_dir_all(base).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn unrepresentable_names_do_not_hide_ranked_files() {
        use std::os::unix::ffi::OsStringExt;
        let base = std::env::temp_dir().join(format!("sqd-test-encoding-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        for i in 0..100u8 {
            let name = OsString::from_vec(vec![0xff, b'a' + i / 26, b'a' + i % 26]);
            fs::write(base.join(name), vec![1; 65_536]).unwrap();
        }
        let valid = base.join("valid.bin");
        fs::write(&valid, vec![1; 4096]).unwrap();
        let t = scan_blocking(&base, ScanLimits::default(), Arc::default());
        let rank = Largest::new(&t, 0);
        assert_eq!(t.get(0).files, 101);
        assert_eq!(rank.rows.len(), 1);
        assert_eq!(rank.rows[0].path, valid);
        fs::remove_dir_all(base).unwrap();
    }

    #[test]
    fn scans_fake_tree() {
        let base = std::env::temp_dir().join(format!("sqd-test-scan-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("a/b")).unwrap();
        fs::write(base.join("a/big.bin"), vec![1u8; 200_000]).unwrap();
        fs::write(base.join("a/b/small.txt"), b"hello").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(&base, base.join("a/loop")).unwrap();
        let t = scan_blocking(&base, ScanLimits { keep_min: 100_000, max_files_per_dir: 10 }, Arc::new(Progress::default()));
        assert_eq!(t.get(t.root).files, 2);
        assert!(t.get(t.root).size >= 200_000);
        let (a, ok) = t.find_path(&base.join("a").to_string_lossy());
        assert!(ok);
        assert!(t.find_child(a, "big.bin").is_some());
        assert!(t.find_child(a, "loop").is_none());
        fs::remove_dir_all(&base).unwrap();
    }
    #[test]
    fn rescans_one_folder_in_place() {
        let base = std::env::temp_dir().join(format!("sqd-test-rescan-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("a/b")).unwrap();
        fs::write(base.join("a/b/one.bin"), vec![1u8; 8192]).unwrap();
        fs::write(base.join("other.bin"), vec![1u8; 200_000]).unwrap();
        let tree: SharedTree = Arc::new(RwLock::new(scan_blocking(&base, ScanLimits::default(), Arc::new(Progress::default()))));
        let (a, before) = {
            let t = tree.read().unwrap();
            let (a, ok) = t.find_path(&base.join("a").to_string_lossy());
            assert!(ok);
            (a, t.get(t.root).size)
        };
        fs::write(base.join("a/b/two.bin"), vec![2u8; 300_000]).unwrap();
        fs::create_dir_all(base.join("a/c")).unwrap();
        let progress = Arc::new(Progress::default());
        rescan_dir(&tree, a, progress.clone());
        assert!(progress.is_done());
        let t = tree.read().unwrap();
        assert!(t.is_alive(a));
        let b = t.find_child(a, "b").unwrap();
        assert!(t.find_child(b, "two.bin").is_some());
        assert!(t.find_child(a, "c").is_some());
        assert_eq!(t.get(a).files, 2);
        assert!(t.get(t.root).size >= before + 300_000);
        assert_eq!(t.get(t.root).files, 3);
        let top = Largest::new(&t, a).rows;
        assert_eq!(top.len(), 2);
        assert_eq!(top[1].path, base.join("a/b/one.bin"));
        drop(t);
        fs::remove_dir_all(&base).unwrap();
    }

    /// APFS clones share their blocks: two of them use the space of one.
    #[cfg(target_os = "macos")]
    #[test]
    fn counts_apfs_clones_once() {
        use std::os::unix::ffi::OsStrExt;
        let base = std::env::temp_dir().join(format!("sqd-test-clone-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        fs::write(base.join("one.bin"), vec![7u8; 1 << 20]).unwrap();
        let c = |p: PathBuf| std::ffi::CString::new(p.as_os_str().as_bytes()).unwrap();
        let (from, to) = (c(base.join("one.bin")), c(base.join("two.bin")));
        // not every file system can clone (the temp folder is APFS on a stock Mac)
        if unsafe { libc::clonefile(from.as_ptr(), to.as_ptr(), 0) } == 0 {
            let t = scan_blocking(&base, ScanLimits::default(), Arc::new(Progress::default()));
            assert_eq!(t.get(t.root).files, 2);
            assert_eq!(t.get(t.root).size, 1 << 20);
        }
        fs::remove_dir_all(&base).unwrap();
    }
}

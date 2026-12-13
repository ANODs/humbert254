//! Experimental scheduling for public verification only.
use std::cell::Cell;
use std::marker::PhantomData;

thread_local! { static ACTIVE: Cell<bool> = const { Cell::new(false) }; }
pub(crate) struct VerifyScope(bool, PhantomData<*mut ()>);
impl VerifyScope {
    pub(crate) fn enter() -> Self {
        Self(ACTIVE.replace(cfg!(feature = "prune-ladders")), PhantomData)
    }
}
impl Drop for VerifyScope {
    fn drop(&mut self) { ACTIVE.set(self.0); }
}

#[inline]
pub(crate) fn enabled() -> bool { cfg!(feature = "prune-ladders") && ACTIVE.get() }

// A chain of masks ordered by inclusion maps to two chains, one below
// epsilon (intersections), one above it (unions). Hence <= d + 1 live masks.
#[inline]
pub(crate) fn plan(eps: &[usize], d: usize) -> [u64; 129] {
    let mut live = [0u64; 129];
    live[0] = 1; // Only output index zero is requested after the last bit.
    for (i, &e) in eps.iter().enumerate() {
        let mut todo = live[i];
        let mut prev = 0u64;
        while todo != 0 {
            let m = todo.trailing_zeros() as usize;
            todo &= todo - 1;
            prev |= (1u64 << (m | e)) | (1u64 << (m & e));
        }
        debug_assert!(prev.count_ones() as usize <= d + 1);
        live[i + 1] = prev;
    }
    live
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_reachable_chains_and_edges() {
        for d in 1..=6 {
            let n = 1usize << d;
            let mut queue = vec![1u64];
            let mut seen = std::collections::HashSet::from([1u64]);
            let mut pos = 0;
            let mut max_len = 0;
            while pos < queue.len() {
                let set = queue[pos];
                pos += 1;
                for e in 0..n {
                    let mut prev = 0u64;
                    for m in 0..n {
                        if set >> m & 1 == 1 { prev |= (1u64 << (m & e)) | (1u64 << (m | e)); }
                    }
                    let mut last = 0;
                    for m in 0..n {
                        if prev >> m & 1 == 1 {
                            assert_eq!(last & m, last);
                            last = m;
                        }
                    }
                    max_len = max_len.max(prev.count_ones() as usize);
                    assert!(max_len <= d + 1);
                    if seen.insert(prev) { queue.push(prev); }
                }
            }
            assert_eq!(max_len, d + 1);
            println!("d={d} reachable={} edges={} max={max_len}", queue.len(), queue.len() * n);
        }
    }
    #[test]
    fn plan_matches_forward_dependency_oracle() {
        for d in 1..=6 {
            let n = 1usize << d;
            let mut x = 1u64;
            for k in 0..64 {
                let mut eps = [0usize; 128];
                for e in &mut eps {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    *e = match k { 0 => 0, 1 => n - 1, _ => x as usize % n };
                }
                let levels = plan(&eps, d);
                let mut ancestry = [0u64; 64];
                for i in 0..n { ancestry[i] = 1u64 << i; }
                for &e in eps.iter().rev() {
                    let old = ancestry;
                    for m in 0..n { ancestry[m] = old[m & e] | old[m | e]; }
                }
                assert_eq!(levels[128], ancestry[0]);
            }
        }
    }
}

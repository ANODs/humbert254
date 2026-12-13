"""Experimental, verifier-only ladder optimization on the Z10 copy."""
from pathlib import Path
z = Path('pqc_v6/track_z10_humbert7sign_rust_e2e')
src = z / 'src'
assert not (src / 'ladder_plan.rs').exists()
with (z / 'Cargo.toml').open('a') as f:
    f.write('\n[features]\nprune-ladders = []\nladder-check = ["prune-ladders"]\n')
with (src / 'lib.rs').open('a') as f:
    f.write('mod ladder_plan;\n')
(src / 'ladder_plan.rs').write_text('''//! Experimental scheduling for public verification only.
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
''')
p = src / 'protocol.rs'
s = p.read_text()
for name in ['prepare_pk_from_wire', 'verify_full', 'verify_diamond_wire']:
    k = s.index('{\n', s.index('pub fn ' + name + '<')) + 2
    s = s[:k] + '    let _verification = crate::ladder_plan::VerifyScope::enter();\n' + s[k:]
p.write_text(s)

def subset_loop(var, live):
    return f'''let mut todo = live[{live}];
        while todo != 0 {{
            let {var} = todo.trailing_zeros() as usize;
            todo &= todo - 1;'''

def install(file, name, args, index, dimension, loop, transform):
    f = src / file
    s = f.read_text()
    start = s.index('fn '+name+'<')
    if s[start-4:start] == 'pub ': start -= 4
    end = s.index('\n}', start) + 2
    old = s[start:end]
    header = old[:old.index('{')+1].replace('mut b_bits:', 'b_bits:')
    dispatch = header + f'''
    if !crate::ladder_plan::enabled() {{
        return {name}_original({args});
    }}
    let result = {name}_pruned({args});
    #[cfg(feature = "ladder-check")]
    assert_eq!(result, {name}_original({args}), "ladder differential check");
    result
}}'''
    original = old.replace('pub fn ', 'fn ', 1).replace(name+'<', name+'_original<', 1)
    optimized = original.replace(name+'_original<', name+'_pruned<', 1)
    split = optimized.index('    for '+index+' in (0..b_bits).rev() {')
    a = optimized.index('\n',split)
    b = optimized.index('        if '+index+' == 0 {',a)
    calc = optimized[a:b]
    eps = 'eps_sub' if index == 'bit_idx' else 'eps'
    prep = f'''    let mut masks = [0usize; 128];
    for {index} in 0..b_bits {{{calc}        masks[{index}] = {eps};
    }}
    let live = crate::ladder_plan::plan(&masks[..b_bits], {dimension});
    for {index} in (0..b_bits).rev() {{
        let {eps} = masks[{index}];
'''
    tail = optimized[b:]
    assert tail.count(loop) == len(transform)
    for var, live in transform:
        tail = tail.replace(loop, subset_loop(var, live), 1)
    if index == 'bit_idx':
        # Reuse two buffers. Each read is confined to the live entries.
        head = optimized[:split].replace('let mut state = [[F::ZERO; 8]; 64];', 'let mut state = &mut [[F::ZERO; 8]; 64];').replace('let mut nxt = [[F::ZERO; 8]; 64];','let mut nxt = &mut [[F::ZERO; 8]; 64];')
        tail = tail.replace('state[..n_sub].copy_from_slice(&nxt[..n_sub]);','std::mem::swap(&mut state, &mut nxt);')
    else:
        head = optimized[:split]
    f.write_text(s[:start]+dispatch+'\n\n'+original+'\n\n'+head+prep+tail+s[end:])

install('kani6d.rs','eval_6d_ladder_ctx','ctx, b_bits, w_vec','bit_idx','d',
        'for sub in 0..n_sub {',[('sub','bit_idx + 1'),('sub','bit_idx')])
install('o7_basis.rs','eval_3d_ladder_cached','inv_u, inv_a, inv_ae, lvl_q, inv_lvl_q, b_bits, w3','bi','3',
        'for m in 0..8 {',[('m','bi')])

#![deny(unsafe_code)]

pub mod compat_time;
#[forbid(unsafe_code)]
pub mod field_trait;
#[forbid(unsafe_code)]
pub mod fp4_limb;
#[forbid(unsafe_code)]
pub mod o5_signer_core;
#[forbid(unsafe_code)]
pub mod quat_o5;
#[forbid(unsafe_code)]
pub mod shake256;
#[forbid(unsafe_code)]
pub mod t2_ferrari;
#[forbid(unsafe_code)]
pub mod u256;

#[forbid(unsafe_code)]
pub mod p208 {
    pub type F2 = crate::fp4_limb::Fp208_2;
    pub mod h5_jac_weil {
        include!("h5_jac_weil.rs");
    }
    pub mod kani4d_verifier {
        include!("kani4d_verifier.rs");
    }
    pub mod e2e_rust_signer {
        include!("e2e_rust_signer.rs");
    }
}

#[cfg(feature = "profile-p251")]
#[forbid(unsafe_code)]
pub mod p251 {
    pub type F2 = crate::fp4_limb::Fp251_2;
    pub mod h5_jac_weil {
        include!("h5_jac_weil.rs");
    }
    pub mod kani4d_verifier {
        include!("kani4d_verifier.rs");
    }
    pub mod e2e_rust_signer {
        include!("e2e_rust_signer.rs");
    }
}

use std::cell::RefCell;

const L_CH: usize = 64;
const PROFILE_P208: u32 = 0;
const PROFILE_P251: u32 = 1;

struct P208State {
    ctx: Option<p208::e2e_rust_signer::SignerCtx>,
    wallets: Vec<(p208::e2e_rust_signer::SecretKey, p208::e2e_rust_signer::PublicKey)>,
    precomp_com: Option<p208::e2e_rust_signer::PrecompCommitment>,
}

impl P208State {
    fn new() -> Self {
        Self {
            ctx: None,
            wallets: Vec::new(),
            precomp_com: None,
        }
    }
}

#[cfg(feature = "profile-p251")]
struct P251State {
    ctx: Option<p251::e2e_rust_signer::SignerCtx>,
    wallets: Vec<(p251::e2e_rust_signer::SecretKey, p251::e2e_rust_signer::PublicKey)>,
    precomp_com: Option<p251::e2e_rust_signer::PrecompCommitment>,
}

#[cfg(feature = "profile-p251")]
impl P251State {
    fn new() -> Self {
        Self {
            ctx: None,
            wallets: Vec::new(),
            precomp_com: None,
        }
    }
}

struct WasmState {
    active_profile: u32,
    p208: P208State,
    #[cfg(feature = "profile-p251")]
    p251: P251State,
    // Safe zero-unsafe input scratch buffers filled via in_clear / in_set_byte
    in_seed: [u8; 32],
    in_nonce: [u8; 32],
    in_pk: Vec<u8>,
    in_cc: [u8; 32],
    in_msg: Vec<u8>,
    in_sig: Vec<u8>,
    // Output buffers read by JS from WebAssembly.Memory via out_ptr() / out_len()
    out_pk: Vec<u8>,
    out_sig: Vec<u8>,
    out_hd_pk: Vec<u8>,
    out_meta: Vec<u8>,
}

impl WasmState {
    fn new() -> Self {
        Self {
            active_profile: PROFILE_P208,
            p208: P208State::new(),
            #[cfg(feature = "profile-p251")]
            p251: P251State::new(),
            in_seed: [0u8; 32],
            in_nonce: [0u8; 32],
            in_pk: Vec::with_capacity(128),
            in_cc: [0u8; 32],
            in_msg: Vec::with_capacity(512),
            in_sig: Vec::with_capacity(256),
            out_pk: Vec::with_capacity(128),
            out_sig: Vec::with_capacity(256),
            out_hd_pk: Vec::with_capacity(128),
            out_meta: Vec::with_capacity(512),
        }
    }
}

thread_local! {
    static STATE: RefCell<WasmState> = RefCell::new(WasmState::new());
}

macro_rules! impl_profile_ops {
    ($mod_path:ident, $state_ty:ty, $fn_init:ident, $fn_kg:ident, $fn_pre:ident, $fn_sign:ident, $fn_ver:ident, $fn_hd_pub:ident, $fn_hd_sk:ident, $profile_id:expr) => {
        fn $fn_init(ps: &mut $state_ty, out_meta: &mut Vec<u8>) -> i32 {
            use crate::field_trait::FieldExt2;
            if ps.ctx.is_none() {
                ps.ctx = Some($mod_path::e2e_rust_signer::SignerCtx::new());
            }
            let pk_len = 2 * $mod_path::F2::BYTE_LEN;
            let meta = format!(
                "{{\"profile\":\"{}\",\"pk_bytes\":{},\"e_ver_base\":{}}}",
                $profile_id,
                pk_len,
                $mod_path::F2::E_VER_BASE
            );
            out_meta.clear();
            out_meta.extend_from_slice(meta.as_bytes());
            1
        }

        fn $fn_kg(
            ps: &mut $state_ty,
            seed: &[u8; 32],
            out_pk: &mut Vec<u8>,
            out_meta: &mut Vec<u8>,
        ) -> i32 {
            if ps.ctx.is_none() {
                ps.ctx = Some($mod_path::e2e_rust_signer::SignerCtx::new());
            }
            let ctx = ps.ctx.as_ref().unwrap();
            let (sk, pk) = $mod_path::e2e_rust_signer::keygen_rust(ctx, seed);
            out_pk.clear();
            out_pk.extend_from_slice(&pk.wire);
            let meta = format!(
                "{{\"profile\":\"{}\",\"pk_bytes\":{},\"e_sk\":{},\"n1_bits\":{}}}",
                $profile_id,
                pk.wire.len(),
                sk.e_sk,
                sk.qres_sk.n1.norm().bit_len()
            );
            out_meta.clear();
            out_meta.extend_from_slice(meta.as_bytes());
            let slot = ps.wallets.len() as i32;
            ps.wallets.push((sk, pk));
            slot
        }

        fn $fn_pre(
            ps: &mut $state_ty,
            nonce: &[u8; 32],
            out_meta: &mut Vec<u8>,
        ) -> i32 {
            let Some(ctx) = ps.ctx.as_ref() else { return 0 };
            let pre = $mod_path::e2e_rust_signer::precompute_commitment(ctx, nonce);
            let tries = pre.com_tries;
            let m_com = pre.qres_com.m_mult;
            ps.precomp_com = Some(pre);
            let meta = format!(
                "{{\"profile\":\"{}\",\"com_tries\":{},\"m_com\":{}}}",
                $profile_id, tries, m_com
            );
            out_meta.clear();
            out_meta.extend_from_slice(meta.as_bytes());
            1
        }

        fn $fn_sign(
            ps: &mut $state_ty,
            slot: usize,
            use_precomp: bool,
            msg: &[u8],
            nonce: &[u8; 32],
            out_sig: &mut Vec<u8>,
            out_meta: &mut Vec<u8>,
        ) -> i32 {
            if ps.ctx.is_none() || slot >= ps.wallets.len() {
                return -1;
            }
            let pre = if use_precomp { ps.precomp_com.take() } else { None };
            let used_precomp = pre.is_some();
            let ctx = ps.ctx.as_ref().unwrap();
            let (ref sk, _) = ps.wallets[slot];
            let (sig, wire, timings) = if let Some(pc) = pre {
                $mod_path::e2e_rust_signer::sign_online(ctx, sk, &pc, msg)
            } else {
                $mod_path::e2e_rust_signer::sign_full(ctx, sk, msg, nonce)
            };
            out_sig.clear();
            out_sig.extend_from_slice(&wire);
            let meta = format!(
                "{{\"profile\":\"{}\",\"sig_bytes\":{},\"e_ver\":{},\"hdr\":{},\"com_tries\":{},\"aux_tries\":{},\"m_com\":{},\"m_aux\":{},\"used_precomp\":{}}}",
                $profile_id,
                wire.len(),
                timings.e_ver,
                sig.hdr,
                timings.com_tries,
                timings.aux_tries,
                timings.m_com,
                timings.m_aux,
                used_precomp
            );
            out_meta.clear();
            out_meta.extend_from_slice(meta.as_bytes());
            wire.len() as i32
        }

        fn $fn_ver(
            ps: &mut $state_ty,
            cached_slot: i32,
            pk_bytes: &[u8],
            msg: &[u8],
            sig_bytes: &[u8],
            out_meta: &mut Vec<u8>,
        ) -> i32 {
            use crate::field_trait::FieldExt2;
            let expected_pk = 2 * $mod_path::F2::BYTE_LEN;
            if ps.ctx.is_none() {
                ps.ctx = Some($mod_path::e2e_rust_signer::SignerCtx::new());
            }
            let ctx = ps.ctx.as_ref().unwrap();
            let Some((pk_a, pk_b)) = $mod_path::e2e_rust_signer::deserialize_pk_wire(pk_bytes) else {
                let err = format!(
                    "{{\"ok\":false,\"profile\":\"{}\",\"error\":\"invalid {} B pk wire encoding\"}}",
                    $profile_id, expected_pk
                );
                out_meta.clear();
                out_meta.extend_from_slice(err.as_bytes());
                return 0;
            };
            let Some(sig) = $mod_path::e2e_rust_signer::deserialize_sig_wire(sig_bytes, L_CH) else {
                let err = format!(
                    "{{\"ok\":false,\"profile\":\"{}\",\"error\":\"invalid signature wire length or field encoding\"}}",
                    $profile_id
                );
                out_meta.clear();
                out_meta.extend_from_slice(err.as_bytes());
                return 0;
            };
            // Only use cached X_pk canonical basis when e_off == 0 (matches E_VER_BASE!)
            let sig_e_off = ((sig.hdr >> 5) & 1) as usize;
            let cached_basis = if cached_slot >= 0 && sig_e_off == 0 {
                let s_idx = cached_slot as usize;
                if s_idx < ps.wallets.len() && ps.wallets[s_idx].1.wire == pk_bytes {
                    Some(&ps.wallets[s_idx].0.cached_pk_basis)
                } else {
                    None
                }
            } else {
                None
            };
            match $mod_path::kani4d_verifier::verify_humbertsign_2d_v2(
                pk_a, pk_b, msg, &sig, L_CH, &ctx.params, cached_basis,
            ) {
                Ok(vt) => {
                    let meta = format!(
                        "{{\"ok\":true,\"profile\":\"{}\",\"e_ver\":{},\"piv\":{},\"n_vanish\":{},\"warm_cache\":{},\"pk_bytes\":{},\"sig_bytes\":{}}}",
                        $profile_id,
                        vt.e_ver,
                        vt.piv,
                        vt.n_vanish,
                        cached_basis.is_some(),
                        pk_bytes.len(),
                        sig_bytes.len()
                    );
                    out_meta.clear();
                    out_meta.extend_from_slice(meta.as_bytes());
                    1
                }
                Err(reason) => {
                    let meta = format!(
                        "{{\"ok\":false,\"profile\":\"{}\",\"error\":\"{}\"}}",
                        $profile_id, reason
                    );
                    out_meta.clear();
                    out_meta.extend_from_slice(meta.as_bytes());
                    0
                }
            }
        }

        fn $fn_hd_pub(
            pk_bytes: &[u8],
            cc: &[u8; 32],
            idx: u32,
            out_hd_pk: &mut Vec<u8>,
            out_meta: &mut Vec<u8>,
        ) -> i32 {
            let Some((pk_a, pk_b)) = $mod_path::e2e_rust_signer::deserialize_pk_wire(pk_bytes) else {
                return -1;
            };
            let pk = $mod_path::e2e_rust_signer::PublicKey {
                pk_a,
                pk_b,
                wire: pk_bytes.to_vec(),
            };
            let (child_pk, _) = $mod_path::e2e_rust_signer::derive_hd_child_pk(&pk, cc, idx);
            let len = child_pk.wire.len() as i32;
            out_hd_pk.clear();
            out_hd_pk.extend_from_slice(&child_pk.wire);
            let meta = format!(
                "{{\"profile\":\"{}\",\"idx\":{},\"pk_bytes\":{}}}",
                $profile_id, idx, len
            );
            out_meta.clear();
            out_meta.extend_from_slice(meta.as_bytes());
            len
        }

        fn $fn_hd_sk(
            ps: &mut $state_ty,
            slot: usize,
            cc: &[u8; 32],
            idx: u32,
            out_hd_pk: &mut Vec<u8>,
            out_meta: &mut Vec<u8>,
        ) -> i32 {
            if ps.ctx.is_none() || slot >= ps.wallets.len() {
                return -1;
            }
            let ctx = ps.ctx.as_ref().unwrap();
            let (ref master_sk, ref master_pk) = ps.wallets[slot];
            let (child_sk, child_pk) =
                $mod_path::e2e_rust_signer::derive_hd_child_sk(ctx, master_sk, master_pk, cc, idx);
            out_hd_pk.clear();
            out_hd_pk.extend_from_slice(&child_pk.wire);
            let meta = format!(
                "{{\"profile\":\"{}\",\"idx\":{},\"pk_bytes\":{},\"e_sk\":{}}}",
                $profile_id,
                idx,
                child_pk.wire.len(),
                child_sk.e_sk
            );
            out_meta.clear();
            out_meta.extend_from_slice(meta.as_bytes());
            let new_slot = ps.wallets.len() as i32;
            ps.wallets.push((child_sk, child_pk));
            new_slot
        }
    };
}

impl_profile_ops!(
    p208,
    P208State,
    p208_init,
    p208_keygen,
    p208_precomp,
    p208_sign,
    p208_verify,
    p208_hd_pub,
    p208_hd_sk,
    "P208_C3"
);

#[cfg(feature = "profile-p251")]
impl_profile_ops!(
    p251,
    P251State,
    p251_init,
    p251_keygen,
    p251_precomp,
    p251_sign,
    p251_verify,
    p251_hd_pub,
    p251_hd_sk,
    "P251_C5"
);

// ============================================================================
// Safe Buffer I/O FFI (0 unsafe blocks!)
// ============================================================================
// Input buffer kinds:
//   0 = seed32 (32 B)
//   1 = nonce32 (32 B)
//   2 = pk (variable: 104 B for P208_C3, 128 B for P251_C5)
//   3 = chain_code32 (32 B)
//   4 = msg (variable bytes)
//   5 = sig (variable bytes)

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn in_clear(kind: u32) {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        match kind {
            0 => st.in_seed = [0u8; 32],
            1 => st.in_nonce = [0u8; 32],
            2 => st.in_pk.clear(),
            3 => st.in_cc = [0u8; 32],
            4 => st.in_msg.clear(),
            5 => st.in_sig.clear(),
            _ => {}
        }
    });
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn in_set_byte(kind: u32, idx: u32, val: u32) {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let b = (val & 0xff) as u8;
        let i = idx as usize;
        match kind {
            0 if i < 32 => st.in_seed[i] = b,
            1 if i < 32 => st.in_nonce[i] = b,
            2 => {
                if i == st.in_pk.len() {
                    st.in_pk.push(b);
                } else if i < st.in_pk.len() {
                    st.in_pk[i] = b;
                }
            }
            3 if i < 32 => st.in_cc[i] = b,
            4 => {
                if i == st.in_msg.len() {
                    st.in_msg.push(b);
                } else if i < st.in_msg.len() {
                    st.in_msg[i] = b;
                }
            }
            5 => {
                if i == st.in_sig.len() {
                    st.in_sig.push(b);
                } else if i < st.in_sig.len() {
                    st.in_sig[i] = b;
                }
            }
            _ => {}
        }
    });
}

// Output buffer kinds:
//   0 = out_pk (104 B or 128 B)
//   1 = out_sig (202 B or 243..244 B)
//   2 = out_hd_pk (104 B or 128 B)
//   3 = out_meta (UTF-8 JSON)

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn out_ptr(kind: u32) -> usize {
    STATE.with(|cell| {
        let st = cell.borrow();
        match kind {
            0 => st.out_pk.as_ptr() as usize,
            1 => st.out_sig.as_ptr() as usize,
            2 => st.out_hd_pk.as_ptr() as usize,
            3 => st.out_meta.as_ptr() as usize,
            _ => 0,
        }
    })
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn out_len(kind: u32) -> usize {
    STATE.with(|cell| {
        let st = cell.borrow();
        match kind {
            0 => st.out_pk.len(),
            1 => st.out_sig.len(),
            2 => st.out_hd_pk.len(),
            3 => st.out_meta.len(),
            _ => 0,
        }
    })
}

// ============================================================================
// Profile Control & Cryptographic FFI
// ============================================================================

/// Returns 1 if profile (0 = P208_C3, 1 = P251_C5) is compiled into this WASM binary.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn has_profile(profile: u32) -> i32 {
    match profile {
        PROFILE_P208 => 1,
        #[cfg(feature = "profile-p251")]
        PROFILE_P251 => 1,
        _ => 0,
    }
}

/// Switch active profile (0 = P208_C3, 1 = P251_C5). Returns 1 on success, 0 if unavailable.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn set_profile(profile: u32) -> i32 {
    if has_profile(profile) == 0 {
        return 0;
    }
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        st.active_profile = profile;
        1
    })
}

/// Returns active profile id (0 = P208_C3, 1 = P251_C5).
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn get_profile() -> u32 {
    STATE.with(|cell| cell.borrow().active_profile)
}

/// Initialize cryptographic context for the active profile. Returns 1 on success.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn init_ctx() -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        match st.active_profile {
            PROFILE_P208 => p208_init(&mut st.p208, &mut st.out_meta),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_init(&mut st.p251, &mut st.out_meta),
            _ => 0,
        }
    })
}

/// Generate a fresh HumbertSign-2D v3 keypair from `in_seed` (32 B) in the active profile.
/// Writes pk (104 B for P208_C3, 128 B for P251_C5) to `out_pk` and returns wallet slot >= 0.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn keygen() -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        let seed = st.in_seed;
        match st.active_profile {
            PROFILE_P208 => p208_keygen(&mut st.p208, &seed, &mut st.out_pk, &mut st.out_meta),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_keygen(&mut st.p251, &seed, &mut st.out_pk, &mut st.out_meta),
            _ => -1,
        }
    })
}

/// Precompute a single commitment `(I_com, qres_com, com_a, com_b, X_com Kani push state)`
/// from `in_nonce` (32 B) for the active profile. Returns 1 on success, 0 if ctx not ready.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn precompute_commit() -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        let nonce = st.in_nonce;
        match st.active_profile {
            PROFILE_P208 => p208_precomp(&mut st.p208, &nonce, &mut st.out_meta),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_precomp(&mut st.p251, &nonce, &mut st.out_meta),
            _ => 0,
        }
    })
}

/// Sign `in_msg` using wallet `slot` and `in_nonce` (32 B) in the active profile.
/// If `use_precomp != 0` and a precomputed commitment is available, uses fast `sign_online`.
/// Writes signature wire bytes to `out_sig` and returns byte length (> 0) or -1 on error.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn sign_tx(slot: u32, use_precomp: u32) -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        let idx = slot as usize;
        let use_pre = use_precomp != 0;
        let nonce = st.in_nonce;
        match st.active_profile {
            PROFILE_P208 => p208_sign(
                &mut st.p208,
                idx,
                use_pre,
                &st.in_msg,
                &nonce,
                &mut st.out_sig,
                &mut st.out_meta,
            ),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_sign(
                &mut st.p251,
                idx,
                use_pre,
                &st.in_msg,
                &nonce,
                &mut st.out_sig,
                &mut st.out_meta,
            ),
            _ => -1,
        }
    })
}

/// Verify `(in_pk, in_msg, in_sig)` in pure safe Rust `verify_humbertsign_2d_v2`.
/// Returns 1 for VALID, 0 for REJECT, and writes diagnostic JSON to `out_meta`.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn verify_tx(cached_slot: i32) -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        match st.active_profile {
            PROFILE_P208 => p208_verify(
                &mut st.p208,
                cached_slot,
                &st.in_pk,
                &st.in_msg,
                &st.in_sig,
                &mut st.out_meta,
            ),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_verify(
                &mut st.p251,
                cached_slot,
                &st.in_pk,
                &st.in_msg,
                &st.in_sig,
                &mut st.out_meta,
            ),
            _ => 0,
        }
    })
}

/// Non-hardened watch-only `Humbert-HD` public child derivation (ZERO secret key!):
/// Derives child pk from `(in_pk, in_cc [32 B], idx)` via 64-step SHAKE256 walk on H_5(F_{p^2}).
/// Writes child pk to `out_hd_pk` and returns byte length (104 or 128), or -1 on error.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn derive_hd_pub(idx: u32) -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        let cc = st.in_cc;
        match st.active_profile {
            PROFILE_P208 => p208_hd_pub(&st.in_pk, &cc, idx, &mut st.out_hd_pk, &mut st.out_meta),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_hd_pub(&st.in_pk, &cc, idx, &mut st.out_hd_pk, &mut st.out_meta),
            _ => -1,
        }
    })
}

/// Non-hardened private `Humbert-HD` child derivation (signing-ready child wallet!):
/// Derives `(child_sk, child_pk)` from `(wallets[slot], in_cc [32 B], idx)`, pushes child into
/// a new wallet slot, writes child pk to `out_hd_pk`, and returns the new wallet slot >= 0.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn derive_hd_sk(slot: u32, idx: u32) -> i32 {
    STATE.with(|cell| {
        let st = &mut *cell.borrow_mut();
        let cc = st.in_cc;
        match st.active_profile {
            PROFILE_P208 => p208_hd_sk(
                &mut st.p208,
                slot as usize,
                &cc,
                idx,
                &mut st.out_hd_pk,
                &mut st.out_meta,
            ),
            #[cfg(feature = "profile-p251")]
            PROFILE_P251 => p251_hd_sk(
                &mut st.p251,
                slot as usize,
                &cc,
                idx,
                &mut st.out_hd_pk,
                &mut st.out_meta,
            ),
            _ => -1,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_profile_e2e(profile_id: u32, expected_pk_len: usize, max_tot_len: usize) {
        assert_eq!(has_profile(profile_id), 1);
        assert_eq!(set_profile(profile_id), 1);
        assert_eq!(get_profile(), profile_id);
        assert_eq!(init_ctx(), 1);

        let seed = [0x11u8; 32];
        in_clear(0);
        for (i, &b) in seed.iter().enumerate() {
            in_set_byte(0, i as u32, b as u32);
        }
        let slot = keygen();
        assert!(slot >= 0);
        let pk = STATE.with(|c| c.borrow().out_pk.clone());
        assert_eq!(pk.len(), expected_pk_len);

        let nonce = [0x73u8; 32];
        let msg = b"HumbertWallet-v3-native-test-TX";
        in_clear(1);
        for (i, &b) in nonce.iter().enumerate() {
            in_set_byte(1, i as u32, b as u32);
        }
        assert_eq!(precompute_commit(), 1);

        in_clear(4);
        for (i, &b) in msg.iter().enumerate() {
            in_set_byte(4, i as u32, b as u32);
        }
        let sig_len = sign_tx(slot as u32, 1);
        assert!(sig_len > 0);
        let sig_pre = STATE.with(|c| c.borrow().out_sig.clone());
        assert_eq!(sig_pre.len(), sig_len as usize);
        assert!(pk.len() + sig_pre.len() <= max_tot_len);

        // Cold and warm verification
        in_clear(2);
        for (i, &b) in pk.iter().enumerate() {
            in_set_byte(2, i as u32, b as u32);
        }
        in_clear(5);
        for (i, &b) in sig_pre.iter().enumerate() {
            in_set_byte(5, i as u32, b as u32);
        }
        assert_eq!(verify_tx(-1), 1, "Cold verify failed");
        assert_eq!(verify_tx(slot), 1, "Warm verify failed");

        // 1-bit forgery rejections
        for &pos in &[0usize, 1 + expected_pk_len / 2, 1 + expected_pk_len + 10, sig_pre.len() - 1] {
            let mut bad = sig_pre.clone();
            bad[pos] ^= 1;
            in_clear(5);
            for (i, &b) in bad.iter().enumerate() {
                in_set_byte(5, i as u32, b as u32);
            }
            assert_eq!(verify_tx(slot), 0, "1-bit forgery accepted at byte {}", pos);
        }

        // Full cold sign (no precomp)
        let mut nonce2 = nonce;
        nonce2[2] ^= 0x55;
        in_clear(1);
        for (i, &b) in nonce2.iter().enumerate() {
            in_set_byte(1, i as u32, b as u32);
        }
        let sig_full_len = sign_tx(slot as u32, 0);
        assert!(sig_full_len > 0);
        let sig_full = STATE.with(|c| c.borrow().out_sig.clone());
        in_clear(5);
        for (i, &b) in sig_full.iter().enumerate() {
            in_set_byte(5, i as u32, b as u32);
        }
        assert_eq!(verify_tx(slot), 1, "Full sign verify failed");

        // Deterministic Humbert-HD watch-only + private child pk match & child signing
        let mut cc = [0u8; 32];
        cc[0] = 0x42;
        cc[31] = 0x07;
        in_clear(2);
        for (i, &b) in pk.iter().enumerate() {
            in_set_byte(2, i as u32, b as u32);
        }
        in_clear(3);
        for (i, &b) in cc.iter().enumerate() {
            in_set_byte(3, i as u32, b as u32);
        }
        assert_eq!(derive_hd_pub(0), expected_pk_len as i32);
        let watch_pk_0 = STATE.with(|c| c.borrow().out_hd_pk.clone());
        // Determinism check
        assert_eq!(derive_hd_pub(0), expected_pk_len as i32);
        let watch_pk_0_again = STATE.with(|c| c.borrow().out_hd_pk.clone());
        assert_eq!(watch_pk_0, watch_pk_0_again);

        let child_slot = derive_hd_sk(slot as u32, 0);
        assert!(child_slot >= 0);
        let priv_pk_0 = STATE.with(|c| c.borrow().out_hd_pk.clone());
        assert_eq!(priv_pk_0, watch_pk_0, "HD child m/0 pk mismatch");

        let cmsg = b"Humbert-HD-Child0-native-TX";
        in_clear(4);
        for (i, &b) in cmsg.iter().enumerate() {
            in_set_byte(4, i as u32, b as u32);
        }
        let csig_len = sign_tx(child_slot as u32, 0);
        assert!(csig_len > 0);
        let csig = STATE.with(|c| c.borrow().out_sig.clone());
        in_clear(2);
        for (i, &b) in watch_pk_0.iter().enumerate() {
            in_set_byte(2, i as u32, b as u32);
        }
        in_clear(5);
        for (i, &b) in csig.iter().enumerate() {
            in_set_byte(5, i as u32, b as u32);
        }
        assert_eq!(verify_tx(-1), 1, "HD child signature verify failed");
    }

    #[test]
    fn e2e_p208_c3_and_p251_c5() {
        test_profile_e2e(PROFILE_P208, 104, 307);
        #[cfg(feature = "profile-p251")]
        test_profile_e2e(PROFILE_P251, 128, 372);
    }
}

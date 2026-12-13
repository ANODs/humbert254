//! Zero-dependency `wasm32-unknown-unknown` WebAssembly module for `HybridSign-v2`
//! (`NIST FIPS 204 ML-DSA-44` + `HumbertSign-2D v4 ZK-NIST-64`).

#![deny(unsafe_code)]

use std::cell::RefCell;

use humbert_hybrid_sdk::humbert_v4::{HumbertPrecompCommitment, HumbertVerifyCtx};
use humbert_hybrid_sdk::hybrid::{
    self, HybridCtx, HybridProfile, HybridSecretKey, PreparedHybridPk,
};

struct ProfileState {
    ctx: Option<HybridCtx>,
    vctx: Option<HumbertVerifyCtx>,
    keys: Vec<(HybridSecretKey, Vec<u8>)>,
    precomp: Option<HumbertPrecompCommitment>,
    prepared_pk: Option<PreparedHybridPk>,
}

impl ProfileState {
    fn new() -> Self {
        Self {
            ctx: None,
            vctx: None,
            keys: Vec::new(),
            precomp: None,
            prepared_pk: None,
        }
    }
}

struct WasmState {
    active: HybridProfile,
    p208: ProfileState,
    p251: ProfileState,
    // Safe zero-unsafe input buffers
    in_seed: [u8; 32],
    in_nonce: [u8; 32],
    in_pk: Vec<u8>,
    in_ctx: Vec<u8>,
    in_msg: Vec<u8>,
    in_sig: Vec<u8>,
    // Output buffers read directly by JS via WebAssembly.Memory
    out_pk: Vec<u8>,
    out_sig: Vec<u8>,
    out_meta: Vec<u8>,
}

impl WasmState {
    fn new() -> Self {
        Self {
            active: HybridProfile::P208C3,
            p208: ProfileState::new(),
            p251: ProfileState::new(),
            in_seed: [0u8; 32],
            in_nonce: [0u8; 32],
            in_pk: Vec::with_capacity(1500),
            in_ctx: Vec::with_capacity(128),
            in_msg: Vec::with_capacity(1024),
            in_sig: Vec::with_capacity(2700),
            out_pk: Vec::with_capacity(1500),
            out_sig: Vec::with_capacity(2700),
            out_meta: Vec::with_capacity(512),
        }
    }

    fn ps_mut(&mut self) -> &mut ProfileState {
        match self.active {
            HybridProfile::P208C3 => &mut self.p208,
            HybridProfile::P251C5 => &mut self.p251,
        }
    }
}

thread_local! {
    static STATE: RefCell<WasmState> = RefCell::new(WasmState::new());
}

// Input buffer kinds:
//   0 = seed32, 1 = nonce32, 2 = pk, 3 = domain_ctx, 4 = msg, 5 = sig
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn in_clear(kind: u32) {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        match kind {
            0 => st.in_seed = [0u8; 32],
            1 => st.in_nonce = [0u8; 32],
            2 => st.in_pk.clear(),
            3 => st.in_ctx.clear(),
            4 => st.in_msg.clear(),
            5 => st.in_sig.clear(),
            _ => {}
        }
    });
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn in_set_byte(kind: u32, idx: u32, val: u8) {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let i = idx as usize;
        match kind {
            0 if i < 32 => st.in_seed[i] = val,
            1 if i < 32 => st.in_nonce[i] = val,
            _ => {}
        }
    });
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn in_push_byte(kind: u32, val: u8) {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        match kind {
            2 => st.in_pk.push(val),
            3 => st.in_ctx.push(val),
            4 => st.in_msg.push(val),
            5 => st.in_sig.push(val),
            _ => {}
        }
    });
}

// Output buffer kinds: 0 = out_pk, 1 = out_sig, 2 = out_meta (UTF-8 JSON)
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn out_ptr(kind: u32) -> *const u8 {
    STATE.with(|cell| {
        let st = cell.borrow();
        match kind {
            0 => st.out_pk.as_ptr(),
            1 => st.out_sig.as_ptr(),
            2 => st.out_meta.as_ptr(),
            _ => std::ptr::null(),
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
            2 => st.out_meta.len(),
            _ => 0,
        }
    })
}

/// Select & initialize profile (`1` = `P208_C3`, `2` = `P251_C5`).
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn init_profile(profile_id: u32) -> i32 {
    let Some(prof) = HybridProfile::from_u8(profile_id as u8) else {
        return -1;
    };
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        st.active = prof;
        let ps = st.ps_mut();
        if ps.ctx.is_none() {
            let ctx = HybridCtx::new(prof);
            ps.vctx = Some(ctx.verify_ctx());
            ps.ctx = Some(ctx);
        }
        let meta = format!(
            "{{\"profile\":\"{}\",\"e_ver\":{},\"pk_bytes\":{},\"sig_bytes\":{}}}",
            prof.name(),
            prof.e_ver(),
            hybrid::hybrid_pk_wire_bytes(prof),
            hybrid::hybrid_sig_wire_bytes(prof),
        );
        st.out_meta.clear();
        st.out_meta.extend_from_slice(meta.as_bytes());
        1
    })
}

/// Generate a HybridSign-v2 keypair using `in_seed`; writes `out_pk`, returns key slot `>= 0`.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn keygen() -> i32 {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let prof = st.active;
        let seed = st.in_seed;
        let ps = st.ps_mut();
        if ps.ctx.is_none() {
            let ctx = HybridCtx::new(prof);
            ps.vctx = Some(ctx.verify_ctx());
            ps.ctx = Some(ctx);
        }
        let ctx = ps.ctx.as_ref().unwrap();
        let (pk, sk, _) = hybrid::keygen(ctx, &seed);
        let slot = ps.keys.len() as i32;
        let pk_len = pk.len();
        ps.keys.push((sk, pk.clone()));
        st.out_pk.clear();
        st.out_pk.extend_from_slice(&pk);
        let meta = format!(
            "{{\"profile\":\"{}\",\"slot\":{},\"pk_bytes\":{}}}",
            prof.name(),
            slot,
            pk_len,
        );
        st.out_meta.clear();
        st.out_meta.extend_from_slice(meta.as_bytes());
        slot
    })
}

/// Offline commitment precomputation using `in_nonce`.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn precompute() -> i32 {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let prof = st.active;
        let nonce = st.in_nonce;
        let ps = st.ps_mut();
        if ps.ctx.is_none() {
            let ctx = HybridCtx::new(prof);
            ps.vctx = Some(ctx.verify_ctx());
            ps.ctx = Some(ctx);
        }
        let ctx = ps.ctx.as_ref().unwrap();
        ps.precomp = Some(hybrid::precompute_commitment(ctx, &nonce));
        1
    })
}

/// Sign `in_msg` with context `in_ctx` and `in_nonce` using key `slot`.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn sign(slot: u32, use_precomp: u32) -> i32 {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let prof = st.active;
        let nonce = st.in_nonce;
        let msg = st.in_msg.clone();
        let dctx = st.in_ctx.clone();
        let ps = st.ps_mut();
        let sidx = slot as usize;
        if ps.ctx.is_none() || sidx >= ps.keys.len() {
            return -1;
        }
        let pre = if use_precomp != 0 { ps.precomp.take() } else { None };
        let ctx = ps.ctx.as_ref().unwrap();
        let (ref sk, _) = ps.keys[sidx];
        let res = if let Some(pc) = pre {
            hybrid::sign_online(ctx, sk, &pc, &msg, &dctx, &nonce)
        } else {
            hybrid::sign(ctx, sk, &msg, &dctx, &nonce)
        };
        let Some((sig, timings)) = res else {
            return -2;
        };
        let sig_len = sig.len();
        st.out_sig.clear();
        st.out_sig.extend_from_slice(&sig);
        let meta = format!(
            "{{\"profile\":\"{}\",\"sig_bytes\":{},\"e_ver\":{},\"gpv_tries\":{}}}",
            prof.name(),
            sig_len,
            timings.humbert.e_ver,
            timings.humbert.gpv_tries,
        );
        st.out_meta.clear();
        st.out_meta.extend_from_slice(meta.as_bytes());
        sig_len as i32
    })
}

/// Precompute `PreparedHybridPk` from `in_pk` for Warm Verify.
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn prepare_pk() -> i32 {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let prof = st.active;
        let pk = st.in_pk.clone();
        let ps = st.ps_mut();
        if ps.vctx.is_none() {
            ps.vctx = Some(HumbertVerifyCtx::new(prof));
        }
        let vctx = ps.vctx.as_ref().unwrap();
        match hybrid::prepare_pk(vctx, &pk) {
            Ok(prep) => {
                ps.prepared_pk = Some(prep);
                1
            }
            Err(e) => {
                let meta = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.as_str());
                st.out_meta.clear();
                st.out_meta.extend_from_slice(meta.as_bytes());
                0
            }
        }
    })
}

/// Verify `in_sig` over `in_msg` + `in_ctx` (cold if `warm == 0`, warm using `prepare_pk()` if `warm != 0`).
#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn verify(warm: u32) -> i32 {
    STATE.with(|cell| {
        let mut st = cell.borrow_mut();
        let prof = st.active;
        let pk = st.in_pk.clone();
        let msg = st.in_msg.clone();
        let dctx = st.in_ctx.clone();
        let sig = st.in_sig.clone();
        let ps = st.ps_mut();
        if ps.vctx.is_none() {
            ps.vctx = Some(HumbertVerifyCtx::new(prof));
        }
        let vctx = ps.vctx.as_ref().unwrap();
        let res = if warm != 0 {
            match ps.prepared_pk.as_ref() {
                Some(prep) => hybrid::verify_warm(vctx, prep, &msg, &dctx, &sig),
                None => hybrid::verify_cold(vctx, &pk, &msg, &dctx, &sig),
            }
        } else {
            hybrid::verify_cold(vctx, &pk, &msg, &dctx, &sig)
        };
        match res {
            Ok(vt) => {
                let meta = format!(
                    "{{\"ok\":true,\"profile\":\"{}\",\"e_ver\":{},\"warm\":{}}}",
                    prof.name(),
                    vt.humbert.e_ver,
                    vt.humbert.warm,
                );
                st.out_meta.clear();
                st.out_meta.extend_from_slice(meta.as_bytes());
                1
            }
            Err(e) => {
                let meta = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.as_str());
                st.out_meta.clear();
                st.out_meta.extend_from_slice(meta.as_bytes());
                0
            }
        }
    })
}

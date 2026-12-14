//! Isolated minimal C ABI static library (`libhumbert_hybrid_ffi.a`) wrapping the
//! `#![forbid(unsafe_code)]` `humbert_hybrid_sdk` core crate.

use std::slice;

use ct_zeroize::Zeroize;
use humbert_hybrid_sdk::humbert_v4::HumbertVerifyCtx;
use humbert_hybrid_sdk::hybrid::{
    self, HybridCtx, HybridProfile, HybridSecretKey, PreparedHybridPk,
};

pub struct HybCtx {
    inner: HybridCtx,
    vctx: HumbertVerifyCtx,
}

pub struct HybPreparedPk {
    inner: PreparedHybridPk,
}

#[no_mangle]
pub extern "C" fn hyb_pk_bytes(profile: u8) -> usize {
    match HybridProfile::from_u8(profile) {
        Some(p) => hybrid::hybrid_pk_wire_bytes(p),
        None => 0,
    }
}

#[no_mangle]
pub extern "C" fn hyb_sig_bytes(profile: u8) -> usize {
    match HybridProfile::from_u8(profile) {
        Some(p) => hybrid::hybrid_sig_wire_bytes(p),
        None => 0,
    }
}

#[no_mangle]
pub extern "C" fn hyb_sk_bytes() -> usize {
    hybrid::SK_WIRE_BYTES
}

#[no_mangle]
pub extern "C" fn hyb_ctx_new(profile: u8) -> *mut HybCtx {
    let Some(p) = HybridProfile::from_u8(profile) else {
        return std::ptr::null_mut();
    };
    let inner = HybridCtx::new(p);
    let vctx = inner.verify_ctx();
    Box::into_raw(Box::new(HybCtx { inner, vctx }))
}

#[no_mangle]
pub unsafe extern "C" fn hyb_ctx_free(ctx: *mut HybCtx) {
    if !ctx.is_null() {
        drop(Box::from_raw(ctx));
    }
}

#[no_mangle]
pub unsafe extern "C" fn hyb_keygen(
    ctx: *const HybCtx,
    seed32: *const u8,
    pk_out: *mut u8,
    pk_cap: usize,
    sk_out: *mut u8,
    sk_cap: usize,
) -> i32 {
    if ctx.is_null() || seed32.is_null() || pk_out.is_null() || sk_out.is_null() {
        return -1;
    }
    let ctx_ref = &*ctx;
    let prof = ctx_ref.inner.profile();
    let pk_need = hybrid::hybrid_pk_wire_bytes(prof);
    let sk_need = hybrid::SK_WIRE_BYTES;
    if pk_cap < pk_need || sk_cap < sk_need {
        return -2;
    }
    let mut seed = [0u8; 32];
    seed.copy_from_slice(slice::from_raw_parts(seed32, 32));
    let (pk, sk, _) = hybrid::keygen(&ctx_ref.inner, &seed);
    seed.zeroize();
    let mut sk_wire = sk.to_wire();
    slice::from_raw_parts_mut(pk_out, pk_need).copy_from_slice(&pk);
    slice::from_raw_parts_mut(sk_out, sk_need).copy_from_slice(&sk_wire);
    sk_wire.zeroize();
    0
}

#[no_mangle]
pub unsafe extern "C" fn hyb_sign(
    ctx: *const HybCtx,
    sk_wire: *const u8,
    sk_len: usize,
    msg: *const u8,
    msg_len: usize,
    domain_ctx: *const u8,
    domain_ctx_len: usize,
    nonce32: *const u8,
    sig_out: *mut u8,
    sig_cap: usize,
) -> i32 {
    if ctx.is_null() || sk_wire.is_null() || nonce32.is_null() || sig_out.is_null() {
        return -1;
    }
    if (msg_len > 0 && msg.is_null()) || (domain_ctx_len > 0 && domain_ctx.is_null()) {
        return -1;
    }
    let ctx_ref = &*ctx;
    let prof = ctx_ref.inner.profile();
    let sig_need = hybrid::hybrid_sig_wire_bytes(prof);
    if sig_cap < sig_need {
        return -2;
    }
    let sk_slice = slice::from_raw_parts(sk_wire, sk_len);
    let Some(sk) = HybridSecretKey::from_wire(&ctx_ref.inner, sk_slice) else {
        return -3;
    };
    let msg_slice = if msg_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(msg, msg_len)
    };
    let dctx_slice = if domain_ctx_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(domain_ctx, domain_ctx_len)
    };
    let mut nonce = [0u8; 32];
    nonce.copy_from_slice(slice::from_raw_parts(nonce32, 32));

    let res = hybrid::sign(&ctx_ref.inner, &sk, msg_slice, dctx_slice, &nonce);
    nonce.zeroize();
    let Some((sig, _)) = res else {
        return -4;
    };
    slice::from_raw_parts_mut(sig_out, sig.len()).copy_from_slice(&sig);
    sig.len() as i32
}

#[no_mangle]
pub unsafe extern "C" fn hyb_verify_cold(
    ctx: *const HybCtx,
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    domain_ctx: *const u8,
    domain_ctx_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> i32 {
    if ctx.is_null() || pk.is_null() || sig.is_null() {
        return -1;
    }
    if (msg_len > 0 && msg.is_null()) || (domain_ctx_len > 0 && domain_ctx.is_null()) {
        return -1;
    }
    let ctx_ref = &*ctx;
    let pk_slice = slice::from_raw_parts(pk, pk_len);
    let sig_slice = slice::from_raw_parts(sig, sig_len);
    let msg_slice = if msg_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(msg, msg_len)
    };
    let dctx_slice = if domain_ctx_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(domain_ctx, domain_ctx_len)
    };

    match hybrid::verify_cold(&ctx_ref.vctx, pk_slice, msg_slice, dctx_slice, sig_slice) {
        Ok(_) => 1,
        Err(_) => 0,
    }
}

#[no_mangle]
pub unsafe extern "C" fn hyb_pk_prepare(
    ctx: *const HybCtx,
    pk: *const u8,
    pk_len: usize,
) -> *mut HybPreparedPk {
    if ctx.is_null() || pk.is_null() {
        return std::ptr::null_mut();
    }
    let ctx_ref = &*ctx;
    let pk_slice = slice::from_raw_parts(pk, pk_len);
    match hybrid::prepare_pk(&ctx_ref.vctx, pk_slice) {
        Ok(inner) => Box::into_raw(Box::new(HybPreparedPk { inner })),
        Err(_) => std::ptr::null_mut(),
    }
}

#[no_mangle]
pub unsafe extern "C" fn hyb_pk_prepare_free(prep: *mut HybPreparedPk) {
    if !prep.is_null() {
        drop(Box::from_raw(prep));
    }
}

#[no_mangle]
pub unsafe extern "C" fn hyb_verify_warm(
    ctx: *const HybCtx,
    prep: *const HybPreparedPk,
    msg: *const u8,
    msg_len: usize,
    domain_ctx: *const u8,
    domain_ctx_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> i32 {
    if ctx.is_null() || prep.is_null() || sig.is_null() {
        return -1;
    }
    if (msg_len > 0 && msg.is_null()) || (domain_ctx_len > 0 && domain_ctx.is_null()) {
        return -1;
    }
    let ctx_ref = &*ctx;
    let prep_ref = &*prep;
    let sig_slice = slice::from_raw_parts(sig, sig_len);
    let msg_slice = if msg_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(msg, msg_len)
    };
    let dctx_slice = if domain_ctx_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(domain_ctx, domain_ctx_len)
    };

    match hybrid::verify_warm(&ctx_ref.vctx, &prep_ref.inner, msg_slice, dctx_slice, sig_slice) {
        Ok(_) => 1,
        Err(_) => 0,
    }
}

/// Valgrind `ctgrind` constant-time taint-tracking audit entry point.
/// Executes all 14 hardened Track Z20 CT kernel families on secret inputs expanded from
/// `secret_bytes[..secret_len]` and writes a 32-byte SHAKE256 digest of all kernel outputs
/// to `out_digest32` so the compiler cannot optimize any kernel away.
/// Returns `0` on full completion, `< 0` on invalid arguments.
#[no_mangle]
pub unsafe extern "C" fn humbert_hybrid_ctgrind_run_kernels(
    secret_bytes: *const u8,
    secret_len: usize,
    out_digest32: *mut u8,
) -> i32 {
    if secret_bytes.is_null() || secret_len == 0 || out_digest32.is_null() {
        return -1;
    }
    let secret_slice = slice::from_raw_parts(secret_bytes, secret_len);
    let mut digest = humbert_hybrid_sdk::ctgrind_probe::run_all_ct_kernels(secret_slice);
    slice::from_raw_parts_mut(out_digest32, 32).copy_from_slice(&digest);
    digest.zeroize();
    0
}

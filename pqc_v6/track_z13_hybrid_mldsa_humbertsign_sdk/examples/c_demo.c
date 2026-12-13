#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "humbert_hybrid.h"

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static int run_profile(uint8_t profile, const char *name) {
    size_t pk_len = hyb_pk_bytes(profile);
    size_t sig_len = hyb_sig_bytes(profile);
    size_t sk_len = hyb_sk_bytes();

    printf("\n--- C ABI Demo: %s (pk=%zu B, sk=%zu B, sig=%zu B) ---\n",
           name, pk_len, sk_len, sig_len);

    HybCtx *ctx = hyb_ctx_new(profile);
    if (!ctx) {
        fprintf(stderr, "FAIL: hyb_ctx_new\n");
        return 1;
    }

    uint8_t *pk = (uint8_t *)malloc(pk_len);
    uint8_t *sk = (uint8_t *)malloc(sk_len);
    uint8_t *sig = (uint8_t *)malloc(sig_len);
    uint8_t seed[32];
    uint8_t nonce[32];
    memset(seed, (int)(0x30 + profile), sizeof(seed));
    memset(nonce, (int)(0x70 + profile), sizeof(nonce));

    double t0 = now_ms();
    int32_t rc = hyb_keygen(ctx, seed, pk, pk_len, sk, sk_len);
    double kg_ms = now_ms() - t0;
    if (rc != 0) {
        fprintf(stderr, "FAIL: hyb_keygen rc=%d\n", rc);
        return 1;
    }
    printf("  keygen     : OK (%.2f ms, header='%c%c%c%c', prof=0x%02x)\n",
           kg_ms, pk[0], pk[1], pk[2], pk[3], pk[4]);

    const char *msg = "Real C11 caller signing firmware blob via HybridSign-v2 (ML-DSA-44 + HumbertSign-2D v4)";
    const char *dctx = "c-abi-demo";

    double t1 = now_ms();
    int32_t out_len = hyb_sign(
        ctx, sk, sk_len,
        (const uint8_t *)msg, strlen(msg),
        (const uint8_t *)dctx, strlen(dctx),
        nonce, sig, sig_len
    );
    double sign_ms = now_ms() - t1;
    if (out_len != (int32_t)sig_len) {
        fprintf(stderr, "FAIL: hyb_sign returned %d (expected %zu)\n", out_len, sig_len);
        return 1;
    }
    printf("  sign       : OK (%.2f ms, %d B)\n", sign_ms, out_len);

    double t2 = now_ms();
    int32_t v_cold = hyb_verify_cold(
        ctx, pk, pk_len,
        (const uint8_t *)msg, strlen(msg),
        (const uint8_t *)dctx, strlen(dctx),
        sig, sig_len
    );
    double vc_ms = now_ms() - t2;
    if (v_cold != 1) {
        fprintf(stderr, "FAIL: hyb_verify_cold returned %d\n", v_cold);
        return 1;
    }
    printf("  verify_cold: VALID (%.3f ms)\n", vc_ms);

    HybPreparedPk *prep = hyb_pk_prepare(ctx, pk, pk_len);
    if (!prep) {
        fprintf(stderr, "FAIL: hyb_pk_prepare\n");
        return 1;
    }
    double t3 = now_ms();
    int32_t v_warm = hyb_verify_warm(
        ctx, prep,
        (const uint8_t *)msg, strlen(msg),
        (const uint8_t *)dctx, strlen(dctx),
        sig, sig_len
    );
    double vw_ms = now_ms() - t3;
    if (v_warm != 1) {
        fprintf(stderr, "FAIL: hyb_verify_warm returned %d\n", v_warm);
        return 1;
    }
    printf("  verify_warm: VALID (%.3f ms)\n", vw_ms);

    /* Tamper test 1: wrong message */
    const char *bad_msg = "Tampered firmware blob!";
    int32_t r1 = hyb_verify_warm(
        ctx, prep,
        (const uint8_t *)bad_msg, strlen(bad_msg),
        (const uint8_t *)dctx, strlen(dctx),
        sig, sig_len
    );
    if (r1 != 0) {
        fprintf(stderr, "FAIL: wrong message not rejected (%d)\n", r1);
        return 1;
    }

    /* Tamper test 2: 1-bit flip in ML-DSA-44 component */
    sig[42] ^= 0x01;
    int32_t r2 = hyb_verify_warm(
        ctx, prep,
        (const uint8_t *)msg, strlen(msg),
        (const uint8_t *)dctx, strlen(dctx),
        sig, sig_len
    );
    sig[42] ^= 0x01;
    if (r2 != 0) {
        fprintf(stderr, "FAIL: ML-DSA 1-bit flip not rejected (%d)\n", r2);
        return 1;
    }

    /* Tamper test 3: 1-bit flip in HumbertSign-2D v4 component */
    sig[sig_len - 10] ^= 0x04;
    double t4 = now_ms();
    int32_t r3 = hyb_verify_warm(
        ctx, prep,
        (const uint8_t *)msg, strlen(msg),
        (const uint8_t *)dctx, strlen(dctx),
        sig, sig_len
    );
    double rej_ms = now_ms() - t4;
    sig[sig_len - 10] ^= 0x04;
    if (r3 != 0) {
        fprintf(stderr, "FAIL: HumbertSign 1-bit flip not rejected (%d)\n", r3);
        return 1;
    }

    /* Tamper test 4: truncation */
    int32_t r4 = hyb_verify_warm(
        ctx, prep,
        (const uint8_t *)msg, strlen(msg),
        (const uint8_t *)dctx, strlen(dctx),
        sig, sig_len - 1
    );
    if (r4 != 0) {
        fprintf(stderr, "FAIL: truncated sig not rejected (%d)\n", r4);
        return 1;
    }

    printf("  tamper tests: ALL 4 REJECTED (wrong-msg=0, mldsa-flip=0, humbert-flip=0 [%.3f ms fast-reject], trunc=0)\n",
           rej_ms);

    hyb_pk_prepare_free(prep);
    hyb_ctx_free(ctx);
    free(pk);
    free(sk);
    free(sig);
    return 0;
}

int main(void) {
    printf("=== humbert_hybrid_ffi C ABI Verification ===\n");
    if (run_profile(HYB_PROFILE_P208_C3, "P208_C3") != 0) return 1;
    if (run_profile(HYB_PROFILE_P251_C5, "P251_C5") != 0) return 1;
    printf("\nALL C ABI TESTS PASSED!\n");
    return 0;
}

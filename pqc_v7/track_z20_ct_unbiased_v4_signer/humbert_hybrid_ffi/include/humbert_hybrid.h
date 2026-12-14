#ifndef HUMBERT_HYBRID_H
#define HUMBERT_HYBRID_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Profile IDs for HybridSign-v2 (NIST FIPS 204 ML-DSA-44 + HumbertSign-2D v4 ZK-NIST-64) */
#define HYB_PROFILE_P208_C3  ((uint8_t)0x01)
#define HYB_PROFILE_P251_C5  ((uint8_t)0x02)

/* Framed wire sizes (5 B "HYB2" + profile header + raw ML-DSA-44 + raw HumbertSign-2D v4) */
#define HYB_P208_PK_BYTES    1421u  /* 5 + 1312 + 104 */
#define HYB_P208_SIG_BYTES   2640u  /* 5 + 2420 + 215 */
#define HYB_P251_PK_BYTES    1445u  /* 5 + 1312 + 128 */
#define HYB_P251_SIG_BYTES   2681u  /* 5 + 2420 + 256 */
#define HYB_SK_BYTES         2599u  /* 6 ("HYB2SK") + 1 + 2560 + 32 */

typedef struct HybCtx HybCtx;
typedef struct HybPreparedPk HybPreparedPk;

size_t hyb_pk_bytes(uint8_t profile);
size_t hyb_sig_bytes(uint8_t profile);
size_t hyb_sk_bytes(void);

HybCtx *hyb_ctx_new(uint8_t profile);
void    hyb_ctx_free(HybCtx *ctx);

/* Returns 0 on success, < 0 on error. */
int32_t hyb_keygen(
    const HybCtx *ctx,
    const uint8_t *seed32,
    uint8_t *pk_out,
    size_t pk_cap,
    uint8_t *sk_out,
    size_t sk_cap
);

/* Returns signature byte length (> 0) on success, < 0 on error. */
int32_t hyb_sign(
    const HybCtx *ctx,
    const uint8_t *sk_wire,
    size_t sk_len,
    const uint8_t *msg,
    size_t msg_len,
    const uint8_t *domain_ctx,
    size_t domain_ctx_len,
    const uint8_t *nonce32,
    uint8_t *sig_out,
    size_t sig_cap
);

/* Returns 1 if VALID, 0 if REJECTED, < 0 on invalid API arguments. */
int32_t hyb_verify_cold(
    const HybCtx *ctx,
    const uint8_t *pk,
    size_t pk_len,
    const uint8_t *msg,
    size_t msg_len,
    const uint8_t *domain_ctx,
    size_t domain_ctx_len,
    const uint8_t *sig,
    size_t sig_len
);

HybPreparedPk *hyb_pk_prepare(const HybCtx *ctx, const uint8_t *pk, size_t pk_len);
void           hyb_pk_prepare_free(HybPreparedPk *prep);

/* Returns 1 if VALID, 0 if REJECTED, < 0 on invalid API arguments. */
int32_t hyb_verify_warm(
    const HybCtx *ctx,
    const HybPreparedPk *prep,
    const uint8_t *msg,
    size_t msg_len,
    const uint8_t *domain_ctx,
    size_t domain_ctx_len,
    const uint8_t *sig,
    size_t sig_len
);

/* Valgrind ctgrind constant-time taint-tracking audit hook across all 14 CT kernel families.
 * Runs all hardened CT kernels on secrets derived from secret_bytes[0..secret_len] and
 * writes a 32-byte SHAKE256 digest of all outputs to out_digest32.
 * Returns 0 on success, < 0 on invalid arguments. */
int32_t humbert_hybrid_ctgrind_run_kernels(
    const uint8_t *secret_bytes,
    size_t secret_len,
    uint8_t *out_digest32
);

#ifdef __cplusplus
}
#endif

#endif /* HUMBERT_HYBRID_H */

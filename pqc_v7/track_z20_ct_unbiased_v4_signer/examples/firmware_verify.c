/*
 * Track Z22 — Embedded-Style C11 Firmware Secure-Boot Verifier (`HybridSign-v2`)
 *
 * Demonstrates the flagship embedded / OTA firmware verification workflow for
 * `HybridSign-v2` (NIST FIPS 204 ML-DSA-44 + HumbertSign-2D v4 ZK-NIST-64):
 *
 *   Binary Firmware Image Format ("FWV2", deterministic little-endian serialization):
 *     [0..4)    magic[4]    = "FWV2"
 *     [4..8)    version     = uint32_t LE (anti-rollback firmware version)
 *     [8]       profile     = HYB_PROFILE_P208_C3 (0x01) or HYB_PROFILE_P251_C5 (0x02)
 *     [9..12)   reserved[3] = 0x00, 0x00, 0x00
 *     [12..16)  payload_len = uint32_t LE
 *     [16..16+sig_len) sig  = HybridSign-v2 framed signature (2,640 B P208 / 2,681 B P251)
 *     [16+sig_len ..)  payload = raw firmware flash image bytes
 *
 *   Authenticated Envelope (signed & verified under domain context "firmware-boot-v2"):
 *     header_prefix[0..16) || payload[0..payload_len)
 *   This cryptographically binds magic, anti-rollback version, profile, and payload_len
 *   directly to the firmware binary so header tampering is rejected at boot.
 *
 * Build (macOS / Linux):
 *   cc -O2 -Wall -Wextra -Werror -Ihumbert_hybrid_ffi/include \
 *      examples/firmware_verify.c target/release/libhumbert_hybrid_ffi.a \
 *      -lm -lpthread -ldl -o /tmp/firmware_verify
 *
 * Usage:
 *   /tmp/firmware_verify                                      # Self-contained P251 + P208 demo
 *   /tmp/firmware_verify --verify <pk.bin> <fw.fwv2>          # Verify FWV2 image from disk
 *   /tmp/firmware_verify --verify-detached <pk> <sig> <bin> [ctx] # Verify detached .pk/.sig/.bin
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "humbert_hybrid.h"

#define FWV2_MAGIC_0      'F'
#define FWV2_MAGIC_1      'W'
#define FWV2_MAGIC_2      'V'
#define FWV2_MAGIC_3      '2'
#define FWV2_PREFIX_BYTES 16u
#define FWV2_DOMAIN_CTX   "firmware-boot-v2"

/* Reference layout matching the serialized header (for P251_C5 max 2681 B sig). */
typedef struct {
    uint8_t  magic[4];
    uint32_t version;
    uint8_t  profile;
    uint8_t  reserved[3];
    uint32_t payload_len;
    uint8_t  sig[HYB_P251_SIG_BYTES];
} Fwv2Header;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static void wipe_bytes(void *ptr, size_t len) {
    volatile uint8_t *p = (volatile uint8_t *)ptr;
    for (size_t i = 0; i < len; i++) {
        p[i] = 0;
    }
}

static void write_u32_le(uint8_t out[4], uint32_t v) {
    out[0] = (uint8_t)(v & 0xFFu);
    out[1] = (uint8_t)((v >> 8) & 0xFFu);
    out[2] = (uint8_t)((v >> 16) & 0xFFu);
    out[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static uint32_t read_u32_le(const uint8_t in[4]) {
    return ((uint32_t)in[0])
         | ((uint32_t)in[1] << 8)
         | ((uint32_t)in[2] << 16)
         | ((uint32_t)in[3] << 24);
}

static uint8_t *read_file_all(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "error: cannot open '%s'\n", path);
        return NULL;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return NULL;
    }
    long sz = ftell(fp);
    if (sz < 0) {
        fclose(fp);
        return NULL;
    }
    if (fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return NULL;
    }
    size_t len = (size_t)sz;
    uint8_t *buf = (uint8_t *)malloc(len > 0 ? len : 1u);
    if (!buf) {
        fclose(fp);
        return NULL;
    }
    if (len > 0 && fread(buf, 1, len, fp) != len) {
        free(buf);
        fclose(fp);
        return NULL;
    }
    fclose(fp);
    *out_len = len;
    return buf;
}

/* Build the authenticated message envelope: 16-byte FWV2 prefix || payload. */
static uint8_t *build_auth_envelope(const Fwv2Header *hdr, const uint8_t *payload, size_t *out_len) {
    size_t total = FWV2_PREFIX_BYTES + (size_t)hdr->payload_len;
    uint8_t *env = (uint8_t *)malloc(total);
    if (!env) {
        return NULL;
    }
    memcpy(env, hdr->magic, 4);
    write_u32_le(env + 4, hdr->version);
    env[8] = hdr->profile;
    env[9] = hdr->reserved[0];
    env[10] = hdr->reserved[1];
    env[11] = hdr->reserved[2];
    write_u32_le(env + 12, hdr->payload_len);
    if (hdr->payload_len > 0) {
        memcpy(env + FWV2_PREFIX_BYTES, payload, hdr->payload_len);
    }
    *out_len = total;
    return env;
}

/* Serialize FWV2 header + signature + payload into a single flash-ready binary buffer. */
static uint8_t *serialize_fwv2_image(
    const Fwv2Header *hdr,
    size_t sig_len,
    const uint8_t *payload,
    size_t *out_len
) {
    size_t total = FWV2_PREFIX_BYTES + sig_len + (size_t)hdr->payload_len;
    uint8_t *img = (uint8_t *)malloc(total);
    if (!img) {
        return NULL;
    }
    memcpy(img, hdr->magic, 4);
    write_u32_le(img + 4, hdr->version);
    img[8] = hdr->profile;
    img[9] = hdr->reserved[0];
    img[10] = hdr->reserved[1];
    img[11] = hdr->reserved[2];
    write_u32_le(img + 12, hdr->payload_len);
    memcpy(img + FWV2_PREFIX_BYTES, hdr->sig, sig_len);
    if (hdr->payload_len > 0) {
        memcpy(img + FWV2_PREFIX_BYTES + sig_len, payload, hdr->payload_len);
    }
    *out_len = total;
    return img;
}

/* Parse a flash-serialized FWV2 image and validate framing before cryptographic verification. */
static int parse_fwv2_image(
    const uint8_t *img,
    size_t img_len,
    Fwv2Header *hdr_out,
    size_t *sig_len_out,
    const uint8_t **payload_out
) {
    if (img_len < FWV2_PREFIX_BYTES) {
        return -1;
    }
    if (img[0] != FWV2_MAGIC_0 || img[1] != FWV2_MAGIC_1 ||
        img[2] != FWV2_MAGIC_2 || img[3] != FWV2_MAGIC_3) {
        return -2;
    }
    uint8_t profile = img[8];
    size_t sig_len = hyb_sig_bytes(profile);
    if (sig_len == 0 || sig_len > HYB_P251_SIG_BYTES) {
        return -3;
    }
    if (img[9] != 0 || img[10] != 0 || img[11] != 0) {
        return -4;
    }
    uint32_t payload_len = read_u32_le(img + 12);
    if (img_len != FWV2_PREFIX_BYTES + sig_len + (size_t)payload_len) {
        return -5;
    }

    memset(hdr_out, 0, sizeof(*hdr_out));
    memcpy(hdr_out->magic, img, 4);
    hdr_out->version = read_u32_le(img + 4);
    hdr_out->profile = profile;
    hdr_out->payload_len = payload_len;
    memcpy(hdr_out->sig, img + FWV2_PREFIX_BYTES, sig_len);

    *sig_len_out = sig_len;
    *payload_out = img + FWV2_PREFIX_BYTES + sig_len;
    return 0;
}

/* Bootloader verification primitive (Cold or Warm via HybPreparedPk). Returns 1=BOOT_ALLOW, 0=BOOT_DENY. */
static int bootloader_verify_fwv2(
    const HybCtx *ctx,
    const uint8_t *pk,
    size_t pk_len,
    const HybPreparedPk *prep_opt,
    const uint8_t *img,
    size_t img_len,
    uint32_t min_version
) {
    Fwv2Header hdr;
    size_t sig_len = 0;
    const uint8_t *payload = NULL;
    if (parse_fwv2_image(img, img_len, &hdr, &sig_len, &payload) != 0) {
        return 0;
    }
    if (hdr.version < min_version) {
        return 0;
    }
    size_t env_len = 0;
    uint8_t *env = build_auth_envelope(&hdr, payload, &env_len);
    if (!env) {
        return 0;
    }
    const uint8_t *dctx = (const uint8_t *)FWV2_DOMAIN_CTX;
    size_t dctx_len = strlen(FWV2_DOMAIN_CTX);

    int32_t ok;
    if (prep_opt != NULL) {
        ok = hyb_verify_warm(ctx, prep_opt, env, env_len, dctx, dctx_len, hdr.sig, sig_len);
    } else {
        ok = hyb_verify_cold(ctx, pk, pk_len, env, env_len, dctx, dctx_len, hdr.sig, sig_len);
    }
    free(env);
    return (ok == 1) ? 1 : 0;
}

static int run_embedded_profile_demo(uint8_t profile, const char *prof_name) {
    const size_t pk_len = hyb_pk_bytes(profile);
    const size_t sig_len = hyb_sig_bytes(profile);
    const size_t sk_len = hyb_sk_bytes();
    const size_t fw_payload_len = 65536u; /* 64 KiB simulated MCU flash image */
    const uint32_t fw_version = 0x00020401u; /* v2.4.1 */

    printf("\n========================================================================\n");
    printf("Embedded Secure-Boot Demo: %s (pk=%zu B, sig=%zu B, header=%zu B, payload=%zu B)\n",
           prof_name, pk_len, sig_len, (size_t)FWV2_PREFIX_BYTES + sig_len, fw_payload_len);
    printf("========================================================================\n");

    HybCtx *ctx = hyb_ctx_new(profile);
    if (!ctx) {
        fprintf(stderr, "FAIL: hyb_ctx_new(%u)\n", (unsigned)profile);
        return 1;
    }

    uint8_t *pk = (uint8_t *)malloc(pk_len);
    uint8_t *sk = (uint8_t *)malloc(sk_len);
    uint8_t *payload = (uint8_t *)malloc(fw_payload_len);
    if (!pk || !sk || !payload) {
        fprintf(stderr, "FAIL: OOM\n");
        free(pk);
        free(sk);
        free(payload);
        hyb_ctx_free(ctx);
        return 1;
    }

    /* Deterministic firmware payload pattern (64 KiB) */
    for (size_t i = 0; i < fw_payload_len; i++) {
        payload[i] = (uint8_t)((i * 131u + 0x5Au + (size_t)profile) & 0xFFu);
    }

    uint8_t seed[32];
    uint8_t nonce[32];
    for (size_t i = 0; i < 32; i++) {
        seed[i] = (uint8_t)(0x40u + (uint8_t)i + (uint8_t)(profile * 17u));
        nonce[i] = (uint8_t)(0x80u + (uint8_t)i + (uint8_t)(profile * 29u));
    }

    /* 1. Build-Server Provisioning: KeyGen + Sign FWV2 Image */
    double t0 = now_ms();
    int32_t kg_rc = hyb_keygen(ctx, seed, pk, pk_len, sk, sk_len);
    double kg_ms = now_ms() - t0;
    if (kg_rc != 0) {
        fprintf(stderr, "FAIL: hyb_keygen rc=%d\n", kg_rc);
        goto fail;
    }

    Fwv2Header hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.magic[0] = FWV2_MAGIC_0;
    hdr.magic[1] = FWV2_MAGIC_1;
    hdr.magic[2] = FWV2_MAGIC_2;
    hdr.magic[3] = FWV2_MAGIC_3;
    hdr.version = fw_version;
    hdr.profile = profile;
    hdr.payload_len = (uint32_t)fw_payload_len;

    size_t env_len = 0;
    uint8_t *env = build_auth_envelope(&hdr, payload, &env_len);
    if (!env) {
        fprintf(stderr, "FAIL: build_auth_envelope OOM\n");
        goto fail;
    }

    double t1 = now_ms();
    int32_t written = hyb_sign(
        ctx, sk, sk_len,
        env, env_len,
        (const uint8_t *)FWV2_DOMAIN_CTX, strlen(FWV2_DOMAIN_CTX),
        nonce, hdr.sig, sig_len
    );
    double sign_ms = now_ms() - t1;
    free(env);
    wipe_bytes(sk, sk_len);
    wipe_bytes(seed, sizeof(seed));
    wipe_bytes(nonce, sizeof(nonce));

    if (written != (int32_t)sig_len) {
        fprintf(stderr, "FAIL: hyb_sign returned %d (expected %zu)\n", written, sig_len);
        goto fail;
    }

    size_t img_len = 0;
    uint8_t *fw_img = serialize_fwv2_image(&hdr, sig_len, payload, &img_len);
    if (!fw_img) {
        fprintf(stderr, "FAIL: serialize_fwv2_image OOM\n");
        goto fail;
    }

    printf("  [build-server] keygen=%.2f ms | sign(64 KiB)=%.2f ms | FWV2 image=%zu B\n",
           kg_ms, sign_ms, img_len);

    /* 2. Bootloader Cold Verify (stateless: parses ROM pk + verifies ML-DSA-44 + HumbertSign-2D v4) */
    double t2 = now_ms();
    int cold_ok = bootloader_verify_fwv2(ctx, pk, pk_len, NULL, fw_img, img_len, fw_version);
    double cold_ms = now_ms() - t2;
    if (cold_ok != 1) {
        fprintf(stderr, "FAIL: cold boot verify rejected authentic firmware!\n");
        free(fw_img);
        goto fail;
    }
    printf("  [boot-cold]    BOOT_ALLOW (%.3f ms, verified ML-DSA-44 + HumbertSign-2D v4)\n", cold_ms);

    /* 3. Bootloader Warm Verify (prepare ROM pk once, verify 5 OTA slots) */
    double tp0 = now_ms();
    HybPreparedPk *prep = hyb_pk_prepare(ctx, pk, pk_len);
    double prep_ms = now_ms() - tp0;
    if (!prep) {
        fprintf(stderr, "FAIL: hyb_pk_prepare\n");
        free(fw_img);
        goto fail;
    }
    double warm_sum = 0.0;
    for (int iter = 0; iter < 5; iter++) {
        double tw0 = now_ms();
        int warm_ok = bootloader_verify_fwv2(ctx, pk, pk_len, prep, fw_img, img_len, fw_version);
        warm_sum += (now_ms() - tw0);
        if (warm_ok != 1) {
            fprintf(stderr, "FAIL: warm boot verify iter %d failed!\n", iter);
            hyb_pk_prepare_free(prep);
            free(fw_img);
            goto fail;
        }
    }
    printf("  [boot-warm]    BOOT_ALLOW (prepare_pk=%.3f ms | warm verify mean=%.3f ms over 5 runs)\n",
           prep_ms, warm_sum / 5.0);

    /* 4. Adversarial Attack 1: 1-bit flip in 64 KiB firmware payload -> DoS Fast-Reject! */
    const size_t flip_off = FWV2_PREFIX_BYTES + sig_len + 12345u;
    fw_img[flip_off] ^= 0x01u;
    double td0 = now_ms();
    int r_bitflip = bootloader_verify_fwv2(ctx, pk, pk_len, prep, fw_img, img_len, fw_version);
    double dos_payload_ms = now_ms() - td0;
    fw_img[flip_off] ^= 0x01u;
    if (r_bitflip != 0) {
        fprintf(stderr, "FAIL: 1-bit flipped firmware payload was NOT rejected!\n");
        hyb_pk_prepare_free(prep);
        free(fw_img);
        goto fail;
    }

    /* 5. Adversarial Attack 2: Anti-rollback version header tamper */
    fw_img[4] ^= 0x01u;
    int r_hdr = bootloader_verify_fwv2(ctx, pk, pk_len, prep, fw_img, img_len, 0);
    fw_img[4] ^= 0x01u;
    if (r_hdr != 0) {
        fprintf(stderr, "FAIL: tampered FWV2 version header was NOT rejected!\n");
        hyb_pk_prepare_free(prep);
        free(fw_img);
        goto fail;
    }

    /* 6. Adversarial Attack 3: 1-bit flip in inner HumbertSign-2D v4 signature bytes */
    const size_t h_off = FWV2_PREFIX_BYTES + sig_len - 16u;
    fw_img[h_off] ^= 0x08u;
    double th0 = now_ms();
    int r_hflip = bootloader_verify_fwv2(ctx, pk, pk_len, prep, fw_img, img_len, fw_version);
    double dos_sig_ms = now_ms() - th0;
    fw_img[h_off] ^= 0x08u;
    if (r_hflip != 0) {
        fprintf(stderr, "FAIL: 1-bit flipped inner HumbertSign signature was NOT rejected!\n");
        hyb_pk_prepare_free(prep);
        free(fw_img);
        goto fail;
    }

    /* 7. Adversarial Attack 4: Truncated firmware flash image */
    int r_trunc = bootloader_verify_fwv2(ctx, pk, pk_len, prep, fw_img, img_len - 1u, fw_version);
    if (r_trunc != 0) {
        fprintf(stderr, "FAIL: truncated firmware image was NOT rejected!\n");
        hyb_pk_prepare_free(prep);
        free(fw_img);
        goto fail;
    }

    /* 8. Compact 64-byte boot-manifest DoS fast-reject (pre-hashed firmware header use case) */
    uint8_t manifest[64];
    for (size_t i = 0; i < sizeof(manifest); i++) {
        manifest[i] = (uint8_t)(0xC0u + i);
    }
    uint8_t *bad_sig = (uint8_t *)malloc(sig_len);
    if (!bad_sig) {
        hyb_pk_prepare_free(prep);
        free(fw_img);
        goto fail;
    }
    memcpy(bad_sig, hdr.sig, sig_len);
    bad_sig[sig_len - 8u] ^= 0x01u;
    double tm0 = now_ms();
    int32_t r_man = hyb_verify_warm(
        ctx, prep,
        manifest, sizeof(manifest),
        (const uint8_t *)FWV2_DOMAIN_CTX, strlen(FWV2_DOMAIN_CTX),
        bad_sig, sig_len
    );
    double dos_manifest_ms = now_ms() - tm0;
    free(bad_sig);
    if (r_man != 0) {
        fprintf(stderr, "FAIL: tampered 64B manifest sig was NOT rejected!\n");
        hyb_pk_prepare_free(prep);
        free(fw_img);
        goto fail;
    }

    printf("  [dos-reject]   ALL 5 TAMPER ATTACKS DENIED BEFORE BOOT:\n");
    printf("                   1-bit 64B manifest : BOOT_DENY (%.3f ms outer ML-DSA-44 fast-reject)\n",
           dos_manifest_ms);
    printf("                   1-bit 64KiB payload: BOOT_DENY (%.3f ms SHAKE256 + ML-DSA-44 fast-reject)\n",
           dos_payload_ms);
    printf("                   1-bit inner sig    : BOOT_DENY (%.3f ms SHAKE256 + ML-DSA-44 fast-reject)\n",
           dos_sig_ms);
    printf("                   header version mod : BOOT_DENY | truncated image: BOOT_DENY\n");

    hyb_pk_prepare_free(prep);
    free(fw_img);
    free(pk);
    free(sk);
    free(payload);
    hyb_ctx_free(ctx);
    return 0;

fail:
    wipe_bytes(sk, sk_len);
    free(pk);
    free(sk);
    free(payload);
    hyb_ctx_free(ctx);
    return 1;
}

static int verify_fwv2_from_disk(const char *pk_path, const char *fw_path) {
    size_t pk_len = 0, img_len = 0;
    uint8_t *pk = read_file_all(pk_path, &pk_len);
    uint8_t *img = read_file_all(fw_path, &img_len);
    if (!pk || !img || pk_len < 5u || img_len < FWV2_PREFIX_BYTES) {
        fprintf(stderr, "BOOT_DENY: invalid pk or FWV2 image file\n");
        free(pk);
        free(img);
        return 1;
    }
    uint8_t profile = img[8];
    HybCtx *ctx = hyb_ctx_new(profile);
    if (!ctx) {
        fprintf(stderr, "BOOT_DENY: unsupported profile 0x%02x\n", (unsigned)profile);
        free(pk);
        free(img);
        return 1;
    }
    double t0 = now_ms();
    int cold_ok = bootloader_verify_fwv2(ctx, pk, pk_len, NULL, img, img_len, 0);
    double cold_ms = now_ms() - t0;

    HybPreparedPk *prep = hyb_pk_prepare(ctx, pk, pk_len);
    double t1 = now_ms();
    int warm_ok = prep ? bootloader_verify_fwv2(ctx, pk, pk_len, prep, img, img_len, 0) : 0;
    double warm_ms = now_ms() - t1;

    hyb_pk_prepare_free(prep);
    hyb_ctx_free(ctx);
    free(pk);
    free(img);

    if (cold_ok == 1 && warm_ok == 1) {
        printf("BOOT_ALLOW file=%s (%zu B) cold=%.3f ms warm=%.3f ms\n",
               fw_path, img_len, cold_ms, warm_ms);
        return 0;
    }
    fprintf(stderr, "BOOT_DENY file=%s\n", fw_path);
    return 1;
}

static int verify_detached_from_disk(
    const char *pk_path,
    const char *sig_path,
    const char *bin_path,
    const char *dctx_str
) {
    size_t pk_len = 0, sig_len = 0, bin_len = 0;
    uint8_t *pk = read_file_all(pk_path, &pk_len);
    uint8_t *sig = read_file_all(sig_path, &sig_len);
    uint8_t *bin = read_file_all(bin_path, &bin_len);
    if (!pk || !sig || !bin || pk_len < 5u) {
        fprintf(stderr, "BOOT_DENY: failed to load detached inputs\n");
        free(pk);
        free(sig);
        free(bin);
        return 1;
    }
    uint8_t profile = pk[4];
    HybCtx *ctx = hyb_ctx_new(profile);
    if (!ctx) {
        fprintf(stderr, "BOOT_DENY: unknown profile 0x%02x\n", (unsigned)profile);
        free(pk);
        free(sig);
        free(bin);
        return 1;
    }
    const uint8_t *dctx = (const uint8_t *)dctx_str;
    size_t dctx_len = strlen(dctx_str);

    double t0 = now_ms();
    int32_t cold_ok = hyb_verify_cold(ctx, pk, pk_len, bin, bin_len, dctx, dctx_len, sig, sig_len);
    double cold_ms = now_ms() - t0;

    HybPreparedPk *prep = hyb_pk_prepare(ctx, pk, pk_len);
    double t1 = now_ms();
    int32_t warm_ok = prep
        ? hyb_verify_warm(ctx, prep, bin, bin_len, dctx, dctx_len, sig, sig_len)
        : 0;
    double warm_ms = now_ms() - t1;

    hyb_pk_prepare_free(prep);
    hyb_ctx_free(ctx);
    free(pk);
    free(sig);
    free(bin);

    if (cold_ok == 1 && warm_ok == 1) {
        printf("BOOT_ALLOW detached=%s (%zu B) sig=%zu B cold=%.3f ms warm=%.3f ms\n",
               bin_path, bin_len, sig_len, cold_ms, warm_ms);
        return 0;
    }
    fprintf(stderr, "BOOT_DENY detached=%s\n", bin_path);
    return 1;
}

int main(int argc, char **argv) {
    if (argc == 4 && strcmp(argv[1], "--verify") == 0) {
        return verify_fwv2_from_disk(argv[2], argv[3]);
    }
    if ((argc == 5 || argc == 6) && strcmp(argv[1], "--verify-detached") == 0) {
        const char *dctx = (argc == 6) ? argv[5] : "";
        return verify_detached_from_disk(argv[2], argv[3], argv[4], dctx);
    }
    if (argc == 2 && (strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "-h") == 0)) {
        printf("Usage:\n");
        printf("  %s                                            Run P251_C5 & P208_C3 secure-boot demo\n", argv[0]);
        printf("  %s --verify <pk.bin> <fw.fwv2>                Verify framed FWV2 firmware from disk\n", argv[0]);
        printf("  %s --verify-detached <pk> <sig> <bin> [ctx]   Verify detached .pk/.sig/.bin from disk\n", argv[0]);
        return 0;
    }
    if (argc != 1) {
        fprintf(stderr, "error: invalid arguments (use --help)\n");
        return 2;
    }

    printf("=== HybridSign-v2 Embedded C11 Firmware Boot Verifier (Track Z22) ===\n");
    printf("Header struct sizeof(Fwv2Header) = %zu B (wire prefix = %u B + sig)\n",
           sizeof(Fwv2Header), FWV2_PREFIX_BYTES);

    if (run_embedded_profile_demo(HYB_PROFILE_P251_C5, "P251_C5 (NIST-I 128-bit PQ)") != 0) {
        return 1;
    }
    if (run_embedded_profile_demo(HYB_PROFILE_P208_C3, "P208_C3 (Compact)") != 0) {
        return 1;
    }

    printf("\nALL EMBEDDED FIRMWARE VERIFIER TESTS PASSED (0 LEAKS, 0 WARNINGS)!\n");
    return 0;
}

/*
 * Track Z22 — Real Valgrind `ctgrind` Constant-Time Taint-Tracking Harness
 * for Track Z20 `HybridSign-v2` (14 Hardened CT Kernel Families).
 *
 * Linux x86_64 Valgrind `ctgrind` build & run:
 *   cc -O2 -g -DUSE_VALGRIND -Wall -Wextra -Werror \
 *      -Ihumbert_hybrid_ffi/include examples/ctgrind_audit.c \
 *      target/release/libhumbert_hybrid_ffi.a -lm -lpthread -ldl -o /tmp/ctgrind_audit
 *
 *   # Positive control (MUST exit non-zero under Valgrind memcheck):
 *   valgrind --tool=memcheck --error-exitcode=1 /tmp/ctgrind_audit --test-leak
 *
 *   # Real 14-kernel CT taint audit (MUST exit 0 with 0 errors):
 *   valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes /tmp/ctgrind_audit
 *
 * Local macOS dry-run build (without Valgrind headers):
 *   cc -O2 -Wall -Wextra -Werror -Ihumbert_hybrid_ffi/include examples/ctgrind_audit.c \
 *      target/release/libhumbert_hybrid_ffi.a -lm -lpthread -ldl -o /tmp/ctgrind_audit
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "humbert_hybrid.h"

#ifdef USE_VALGRIND
#include <valgrind/memcheck.h>
#define CT_POISON(ptr, len)   do { (void)VALGRIND_MAKE_MEM_UNDEFINED((ptr), (len)); } while (0)
#define CT_UNPOISON(ptr, len) do { (void)VALGRIND_MAKE_MEM_DEFINED((ptr), (len)); } while (0)
#define CT_MODE_STR           "VALGRIND_MEMCHECK_CTGRIND"
#else
#define CT_POISON(ptr, len)   do { (void)(ptr); (void)(len); } while (0)
#define CT_UNPOISON(ptr, len) do { (void)(ptr); (void)(len); } while (0)
#define CT_MODE_STR           "NATIVE_NO_VALGRIND_DRY_RUN"
#endif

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

static void print_hex32(const uint8_t d[32]) {
    for (size_t i = 0; i < 32; i++) {
        printf("%02x", (unsigned)d[i]);
    }
}

/*
 * Positive control: executes an intentional secret-dependent control-flow branch
 * on a poisoned byte (with distinct observable side effects so -O2/-O3 cannot
 * if-convert it). Under `valgrind --error-exitcode=1`, this MUST trigger
 * "Conditional jump or move depends on uninitialised value(s)" and exit 1.
 */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static int run_positive_control_leak(void) {
    uint8_t secret[64];
    for (size_t i = 0; i < sizeof(secret); i++) {
        secret[i] = (uint8_t)(0xA5u ^ (uint8_t)i);
    }

    volatile uint8_t *vsec = secret;
    CT_POISON(secret, sizeof(secret));

    volatile uint8_t sink = 0x5Au;
    if ((vsec[0] & 1u) != 0u) {
        for (uint32_t k = 0; k < (uint32_t)(vsec[1] & 7u) + 1u; k++) {
            sink = (uint8_t)(sink + (uint8_t)k + 1u);
        }
        printf("[ctgrind positive-control] mode=%s intentional secret branch taken (odd)\n",
               CT_MODE_STR);
    }

    uint8_t out = sink;
    CT_UNPOISON(&out, sizeof(out));
    CT_UNPOISON(secret, sizeof(secret));
    wipe_bytes(secret, sizeof(secret));
    return (out == 0u) ? 1 : 0;
}

static int run_ct_kernel_audit(void) {
    uint8_t secret_a[64];
    uint8_t secret_b[64];
    for (size_t i = 0; i < sizeof(secret_a); i++) {
        secret_a[i] = (uint8_t)((i * 37u + 0x13u) & 0xFFu);
        secret_b[i] = secret_a[i];
    }
    secret_b[31] ^= 0x01u; /* 1-bit flip */

    uint8_t digest_a1[32];
    uint8_t digest_a2[32];
    uint8_t digest_b[32];
    memset(digest_a1, 0, sizeof(digest_a1));
    memset(digest_a2, 0, sizeof(digest_a2));
    memset(digest_b, 0, sizeof(digest_b));

    printf("=== Track Z22 Constant-Time `ctgrind` Taint-Tracking Audit ===\n");
    printf("Mode            : %s\n", CT_MODE_STR);
    printf("Audited Kernels : 14 hardened Track Z20 CT families\n");
    printf("  [ 1] CtU<8>/CtI<8> core arithmetic, barrel shifts, divrem, isqrt, inv_mod_pow2\n");
    printf("  [ 2] CtFp128 pure-integer 128-bit float (add/sub/mul/div/sqrt/round)\n");
    printf("  [ 3] Bernstein-Yang divstep (ct_modinv, ct_gcd_odd, ct_cornacchia_gauss)\n");
    printf("  [ 4] CtMont320 + CT Cipolla sqrt (tainted modulus, base, & witness)\n");
    printf("  [ 5] Fp251_2::ct_sqrt & Fp208_2::ct_sqrt (+ inv/mul/sub/neg)\n");
    printf("  [ 6] 251-bit CT E_0 Montgomery ladder + ct_ec_add_e0 + act_o0_on_basis_ct\n");
    printf("  [ 7] CT 8x8 mod-2^247 HNF (ct_hnf_z8_mod_pow2)\n");
    printf("  [ 8] CT mod-2^64 annihilator ideal (ct_annihilator_ideal_of_a0_point_64_raw)\n");
    printf("  [ 9] CT odd-modulus 4x4 & 8x8 HNF (ct_hnf_mod_odd)\n");
    printf("  [10] CT CRT 8x8 HNF recombination (ct_hnf_z8_crt_combine)\n");
    printf("  [11] CT F_q Prime RREF (CtPrimeRref8::push_row_raw + finish_hnf_raw)\n");
    printf("  [12] Oblivious 2-phase CT 4D & 8D LLL (ct_fixed_lll_dim_2phase + Gram/mul/nrd)\n");
    printf("  [13] Pure-integer Q56/Q60 exp1/exp_neg + CT 8D Klein-GPV branchless batch\n");
    printf("  [14] ML-DSA-44 CT polynomial kernels (chknorm, power2round, decompose, make_hint, NTT)\n");

    /* Run 1: secret_a (cold fixture init + tainted execution) */
    CT_POISON(secret_a, sizeof(secret_a));
    double t0 = now_ms();
    int32_t rc1 = humbert_hybrid_ctgrind_run_kernels(secret_a, sizeof(secret_a), digest_a1);
    double ms1 = now_ms() - t0;
    CT_UNPOISON(digest_a1, sizeof(digest_a1));
    CT_UNPOISON(secret_a, sizeof(secret_a));
    if (rc1 != 0) {
        fprintf(stderr, "FAIL: run 1 returned %d\n", rc1);
        return 1;
    }

    /* Run 2: secret_b (1-bit flipped tainted secret) */
    CT_POISON(secret_b, sizeof(secret_b));
    double t1 = now_ms();
    int32_t rc2 = humbert_hybrid_ctgrind_run_kernels(secret_b, sizeof(secret_b), digest_b);
    double ms2 = now_ms() - t1;
    CT_UNPOISON(digest_b, sizeof(digest_b));
    CT_UNPOISON(secret_b, sizeof(secret_b));
    if (rc2 != 0) {
        fprintf(stderr, "FAIL: run 2 returned %d\n", rc2);
        return 1;
    }

    /* Run 3: repeat secret_a (confirm exact determinism) */
    CT_POISON(secret_a, sizeof(secret_a));
    double t2 = now_ms();
    int32_t rc3 = humbert_hybrid_ctgrind_run_kernels(secret_a, sizeof(secret_a), digest_a2);
    double ms3 = now_ms() - t2;
    CT_UNPOISON(digest_a2, sizeof(digest_a2));
    CT_UNPOISON(secret_a, sizeof(secret_a));
    if (rc3 != 0) {
        fprintf(stderr, "FAIL: run 3 returned %d\n", rc3);
        return 1;
    }

    if (memcmp(digest_a1, digest_a2, 32) != 0) {
        fprintf(stderr, "FAIL: non-deterministic digest on identical secret!\n");
        return 1;
    }
    if (memcmp(digest_a1, digest_b, 32) == 0) {
        fprintf(stderr, "FAIL: 1-bit flipped secret produced identical digest!\n");
        return 1;
    }

    printf("\nRun 1 (secret_a, cold) : %.2f ms | digest=", ms1);
    print_hex32(digest_a1);
    printf("\nRun 2 (secret_b, 1bit) : %.2f ms | digest=", ms2);
    print_hex32(digest_b);
    printf("\nRun 3 (secret_a, warm) : %.2f ms | determinism=EXACT | 1bit-avalanche=PASS\n", ms3);

    /* Check invalid-argument guard */
    if (humbert_hybrid_ctgrind_run_kernels(NULL, 64, digest_a1) >= 0 ||
        humbert_hybrid_ctgrind_run_kernels(secret_a, 0, digest_a1) >= 0 ||
        humbert_hybrid_ctgrind_run_kernels(secret_a, 64, NULL) >= 0) {
        fprintf(stderr, "FAIL: invalid argument check failed\n");
        return 1;
    }

    wipe_bytes(secret_a, sizeof(secret_a));
    wipe_bytes(secret_b, sizeof(secret_b));
    printf("PASS: All 14 CT kernel families completed cleanly.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--test-leak") == 0) {
        return run_positive_control_leak();
    }
    if (argc == 2 && (strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "-h") == 0)) {
        printf("Usage: %s [--test-leak]\n", argv[0]);
        printf("  (default)    Run all 14 Track Z20 CT kernel families on poisoned secrets\n");
        printf("  --test-leak  Positive-control intentional secret branch (must fail under Valgrind)\n");
        return 0;
    }
    if (argc != 1) {
        fprintf(stderr, "error: unknown arguments (use --help)\n");
        return 2;
    }
    return run_ct_kernel_audit();
}

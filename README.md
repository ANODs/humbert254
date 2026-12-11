# Humbert254 & HumbertSign: Verified Real-Multiplication Cryptography, Post-Quantum Isogenies ($\mathcal{H}_5$ & $\mathcal{H}_7$), and 135 Lean 4 Proofs

**Author:** Timofei Timoshkin (`timoshkin.timofey@gmail.com`)  
**Live Interactive Browser Lab (5 live tabs — BigInt DH/qDSA, Ramanujan graphs, $n=7$ quartic, Lean 4 explorer, & PQC v2 Lab):** https://anods.github.io/humbert254/  
**GitHub Repository:** https://github.com/ANODs/humbert254

### Standalone Preprint Papers (`paper/`)
1. **Paper 1 (Unified Humbert254 — IACR ePrint submission `xxxx/114045`):** [`paper/main.pdf`](./paper/main.pdf)  
   *From Elliptic Power-Residue Autocorrelations to Verified Classical & Post-Quantum Real-Multiplication Cryptography, Higher-Genus Moduli, and Algebraic DLP Barriers.*
2. **Paper 2 (Standalone PQC — `HumbertSign` on $\mathcal{H}_5$):** [`paper/HumbertSign_Standalone_Paper.pdf`](./paper/HumbertSign_Standalone_Paper.pdf)  
   *HumbertSign: Post-Quantum Signatures, Closed-Form Kummer Pushforward, Totally-Positive Split-Prime Isogenies, and Verified $\mathcal{O}_5$-KLPT Arithmetic on the Humbert Surface $\mathcal{H}_5$.*
3. **Paper 3 (Standalone Genus-3 PQC — Cubic RM on $\mathcal{H}_7$):** [`paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf`](./paper/Genus3_H7_CubicRM_Isogenies_Paper.pdf)  
   *Nine-Regular Cubic Real-Multiplication $(2,2,2)$-Isogenies on Genus-3 Smooth Plane Quartics and the Hilbert Modular Threefold $\mathcal{H}_7$.*

---

## Core Contributions

### 1. New Post-Quantum Suite (`pqc_v2/`) — `HumbertSign`, $\Phi_t$ Pushforward, $\pi_5/\pi_{11}$ Tower & Genus-3 $\mathcal{H}_7$
- **Closed-Form Kummer $(2,2)$-Isogeny Pushforward $\Phi_t : \mathcal{K}_{a,b} \to \mathcal{K}_{a',b'}$ (`pqc_v2/track_a_kummer_push/`):**
  - Exact 20-polynomial quadratic formula in Cassels–Flynn coordinates (**`3S + 39M + 0I`**, zero sextic factoring, zero Jacobian lifts).
  - Apple M4 Pro Rust (`rust_h5_push`): **`630–661 ns/point`**, **`0.92–0.98 ms`** for a full 128-step $(2^{128}, 2^{128})$-chain pushing 3 points simultaneously.
- **`HumbertSign` Signatures & Cryptographic-Scale $\mathcal{O}_5$-KLPT (`pqc_v2/track_c_humbertsign_splitl/`, `track_d_humbertsign_signer/`):**
  - Dual-compressed zero-field-element signatures (40/40 PASS, 12/12 forgery REJECT on real superspecial $\mathcal{H}_5$ graphs).
  - Certified Crandall primes **`P136_257 = 2^{136} - 257`** (SQIsign-I matched) and **`P256_617 = 2^{256} - 617`** (ultra-conservative `2^{126.3}` Grover–CS margin), both with $v_3(p^2-1) = 1$ (0-loop Frobenius `cbrt`).
  - **Zero-Unit-Obstruction Theorem:** $\varepsilon = 2 + \phi = (1 + \phi)^2$ is a perfect square in norm-Euclidean $\mathcal{O}_5[i]$.
  - **Measured `O_5`-KLPT + Rust M4 Pro Verify:**
    - `P136_257` Raw $\mathcal{O}_5$-KLPT ($e_2 = 452$, 20/20 PASS): **`pk + sig = 198 B`** (smaller than SQIsign-NIST-R2 `213 B` even before 2D-Kani compression to **`153 B`**!), `Sign = 66.1 ms` (Python), `Verify = 8.03 ms` raw / `5.40 ms` Kani / `1.41 ms` explicit-root (Rust).
    - `P256_617` Raw $\mathcal{O}_5$-KLPT ($e_2 = 811$, 10/10 PASS): **`pk + sig = 347 B`** (`273 B` 2D-Kani), `Sign = 387.1 ms` (Python), `Verify = 31.27 ms` raw / `21.43 ms` Kani / `4.72 ms` explicit-root (Rust).
- **Totally-Positive Split-Prime Isogenies ($\pi_5 = 3+\phi$, 6-regular; $\pi_{11} = 3-\phi$, 12-regular):**
  - Degree-$\ell$ (not $\ell^2$) principally polarized $\mathcal{H}_5$-closed correspondences; 46-digit Hilbert verification, 100% Hecke commutativity & Ramanujan spectral gaps across 9 primes ($p = 11\dots 53$), exact $0.00$ matrix isomorphism at $p = 29$.
- **Genus-3 Cubic RM 9-Regular $(2,2,2)$-Isogenies on $\mathcal{H}_7$ (`pqc_v2/track_b_genus3_pqc/`):**
  - Universal $\mathbb{F}_8$-symplectic lemma collapses 135 general $(2,2,2)$-kernels to **exact 9 $= |\mathbb{P}^1(\mathbb{F}_8)|$** (3.00 bits/step) with canonical bijection $\Theta_{\mathrm{even}} \leftrightarrow \binom{\mathbb{P}^1(\mathbb{F}_8)}{2}$ (36 even thetas, 8 per line; $28 = 4\cdot 7$ bitangents).
  - 60-digit global Sylvester resultant proof that all 9/9 codomains of $Q_{E,T}$ are smooth plane quartics stepping into the genuine 3D Hilbert modular threefold $\mathcal{H}_7$; 5 explicit superspecial $Q_{E,T}$ seeds ($p=29,71,83,97$; $\#Q(\mathbb{F}_{29^2}) = 1016$ Hasse–Weil maximal); Eichler mass $|V| \sim p^3/84$ (**87.5-bit $p$** for Grover-128, **130.1-bit $p$** for Tani-$|V|^{1/3}$-128).

### 2. Classical Constant-Time Genus-2 RM (`rust/`, `curve_gen/`) — Faster than OpenSSL ARM64 `X25519`
- Certified twist-secure 251-bit prime-order curve **`Humbert254`** over $p = 2^{127} - 14{,}420{,}319$ ($\operatorname{Aut}(X) = \{\pm 1\}$, 125.0-bit curve & twist security, zero Pollard-$\rho$ automorphism loss).
- **Apple M4 Pro Rust CT Benchmarks:** 2D GLV Fixed CT **`14.30–14.52 µs`** (**1.24×–1.26× faster** than OpenSSL ARM64 `X25519` at `17.99 µs`), Var CT **`15.80–15.97 µs`**, Kummer-only 64B `qDSA` (`20.3 / 43.8 µs`), cubic RM $\phi(k)$ in **`98 ns`**, plus PQC v1 Ferrari $(2,2)$ hash (`11.78–14.78 µs`/2-bit, 266×–356× over CZ) and `409 ns` $\psi_5 = \sqrt{5}$.

### 3. Standalone Lean 4.36 Formal Verification — **135 Public Theorems · 9,378 Lines · 10 Files · 0 `sorry`**
Zero Mathlib, zero `sorry`, zero `native_decide`, zero warnings, strictly standard axioms (`[propext, Classical.choice, Quot.sound]` or empty):
- **Core `Humbert254` (6 files, 6,351 lines, 71 theorems):** `EllipticDicksonModuli.lean` (14), `KummerRM5Endomorphism.lean` (11), `DLPBarriers.lean` (15), `Phi7QuarticRM.lean` (10), `H5RichelotPQC.lean` (9), `Humbert5Isogenies.lean` (12).
- **New `PQC v2` (4 files, 3,027 lines, 64 theorems):** `H5KummerPushforward.lean` (16), `Genus3CubicRMIsogeny.lean` (17), `H5TotallyPositiveIsogenies.lean` (16), `O5GaussianCornacchia.lean` (15).

---

## Quick Verification (Single Command)

```bash
# Fast verification (all 5 Rust crates + curve check + 8 fast Lean 4 files, ~70s):
./verify_all.sh --fast

# Full verification (includes all 10 Lean 4.36 files = 135 theorems):
./verify_all.sh
```

# Humbert254: Verified Classical & Post-Quantum Real-Multiplication Cryptography, Higher-Genus Moduli ($n=5,7,9,11$), and Algebraic DLP Barriers

**Author:** Timofei Timoshkin (`timoshkin.timofey@gmail.com`)  
**Live Interactive Lab (runs real 251-bit BigInt crypto & $n=7$ quartic geometry in browser):** https://anods.github.io/humbert254/  
**Preprint PDF:** [`paper/main.pdf`](./paper/main.pdf) · **GitHub Repository:** https://github.com/ANODs/humbert254

A self-contained, reproducible research artifact uniting four pillars built on the elliptic-Dickson real-multiplication (RM) tower $X_{E,T}^{(n)}$ ($n = 2g + 1$):

1. **Classical Constant-Time Cryptography (`rust/`) — Faster than OpenSSL ARM64 `X25519`:**
   - Certified twist-secure 251-bit prime-order curve **`Humbert254`** over the 127-bit Crandall prime $p = 2^{127} - 14{,}420{,}319$ ($N = 16\cdot q_{251\text{b}}$, twist $N' = 16\cdot q'_{250\text{b}}$, $\operatorname{Aut}(X)=\{\pm 1\}$, 125.0-bit curve & twist Pollard-$\rho$ security with zero finite-automorphism loss).
   - Minimal **degree-3 cubic** Kummer surface RM endomorphism matrix $M(k)$ ($101.0$\,ns on Apple M4 Pro; zero square roots, zero Jacobian lifts).
   - Zero-dependency, strictly constant-time Rust implementation:
     - **2D GLV 125-bit Fixed-Base CT:** `14.52 µs` (`68,865 op/s`, **1.24× faster** than OpenSSL ARM64 `X25519` at `17.99 µs`)
     - **2D GLV 125-bit Variable-Base CT:** `15.97 µs` (`62,614 op/s`, **1.13× faster** than OpenSSL ARM64 `X25519`)
     - **`X-Humbert254` DH (32B full API):** `23.32 µs`
     - **`qDSA-Humbert254` Signatures (64B, Kummer-only):** `20.42 µs` sign / `44.70 µs` verify
     - **`EC-Dickson PRF`** module backed by sharp elliptic character-sum autocorrelation bounds.
   - Local obstruction theorem proving $\mathcal{H}_5(2,4)^{\mathrm{sm}}(\mathbb{F}_p) = \emptyset$ for $p \in \{11, 13, 29, 41\}$ (plus exhaustive 24.37M-tuple Rust scan), ruling out BCHL-style tiny-integer theta constants on $\mathcal{H}_5$.

2. **Post-Quantum Dimension-2 Isogenies (`pqc_isogenies/`):**
   - Self-$(5,5)$-isogeny $\psi_5 = \sqrt{5} = 2\phi+1 = \mathrm{DADD}(\phi^{-1}(P),\phi(P),P)$ in **`407–426 ns`**.
   - Closed-form 5-regular $(2,2)$-isogeny correspondence $T_2$ on $\mathcal{H}_5$ with 19-term birational backtracking involution $t_{\text{back}} = 256\,\widetilde{Q}H_6/H_5^2$ (`+6M + 0I`).
   - **Euler–Ferrari quartic solver (266×–349× speedup over Cantor–Zassenhaus):**
     - 128-bit $\mathbb{F}_{p^2}$ (`P2477` / `P237`): **`12.00–14.78 µs` per 2-bit step** (`6.00–7.39 µs/bit`)
     - 256-bit quantum-secure $\mathbb{F}_{p^2}$ (`P256_617`): **`33.13 µs` per 2-bit step** (`16.57 µs/bit`)

3. **Higher-Genus Real-Multiplication Tower (`higher_genus_rm/`):**
   - Explicit 9-term bidegree-$(2,1)$ geometric correspondence $\Phi_7(Z; W)$ realizing cubic RM $\phi_7$ ($\phi_7^3+\phi_7^2-2\phi_7-1=0$) directly on the smooth plane quartic $Q_{E,T}(Z_1,Z_2,Z_3)=0$ via $L_P \cap C_P$ and a universal bidegree-$(4,4)$ preservation syzygy.
   - Composite $n=9$ (proving the genus-1 quotient is $X_{E,3T}^{(3)}$ with 3D primitive RM $\mathbb{Z}[2\cos(2\pi/9)]$), genus-5 non-trigonal complete intersection for $n=11$, and the unified odd-$n$ theorem $\operatorname{Jac}(X_{E,T}^{(n)}) \sim \prod_{d\mid n,\,d>1} A_{\text{prim}}^{(d)}(E, (n/d)T)$.

4. **Standalone Lean 4.36 Formal Verification (`lean/`, `higher_genus_rm/`, `pqc_isogenies/`) — 71 Theorems, 6,351 Lines, 0 `sorry`:**
   - `lean/EllipticDicksonModuli.lean` (14 theorems): $n=5,7$ models, discriminants, $\tau_{\mathrm{mod}}$, TTV, quartic.
   - `lean/KummerRM5Endomorphism.lean` (11 theorems): $M^T=\sigma(M)$, all 256 rank-1 minors, degree-12 $K(M_0)=Q\cdot K$, infinite order $\phi^n \neq \pm 1$.
   - `lean/DLPBarriers.lean` (15 theorems): Semaev 1D-slice Coppersmith ceiling, $p$-adic vanishing/coboundary masking, affine folding $\le 4D$ root bound, FMM $\Omega((Bp)^{2/3})$, KLM $\binom{B}{k}$ tree depth.
   - `higher_genus_rm/Phi7QuarticRM.lean` (10 theorems): $\Phi_7$ collinearity, preservation syzygy, eigenmatrix, $n=9,11$ RM factorizations.
   - `pqc_isogenies/H5RichelotPQC.lean` (9 theorems) & `pqc_isogenies/Humbert5Isogenies.lean` (12 theorems): $\psi_5^2=5$, $\operatorname{disc}_t(R_5)=5\cdot\square$, $H_2=Q_2 R_5$, $H_4=Q_4 R_5$, $H_3^2-5H_1H_5-20H_0H_6=Q_{\text{cl}} R_5$, $\mathcal{D}_{\text{split}}$ Bézout eliminant, $E\times E$ split rigidity, and $(2,2)$-isogeny $X_{1,3/2}\to(Y^2=Z^5-1)$ at $t=-4$.

---

## Quick Verification (Single Command)

```bash
# Fast verification (Rust suites + curve check + fast Lean files + PDF build, ~35s):
./verify_all.sh --fast

# Full verification (includes all 6 Lean 4 files = 71 theorems, ~5 min):
./verify_all.sh
```

## Directory Layout

```text
research/humbert254/
├── README.md
├── verify_all.sh                    # End-to-end reproducible verification script
├── paper/
│   ├── main.tex                     # Unified IACR ePrint / CHES / ANTS LaTeX paper
│   └── main.pdf                     # Compiled PDF
├── rust/                            # Constant-time Humbert254 crate (DH + qDSA + PRF)
├── curve_gen/                       # H_5 small-theta obstruction + Humbert254 curve certification
├── pqc_isogenies/                   # PQC (5,5) & (2,2) Ferrari Rust crates + Lean 4 proofs
├── higher_genus_rm/                 # n=7 explicit phi_7 on Q_{E,T}, n=9,11 + Phi7QuarticRM.lean
└── lean/                            # EllipticDicksonModuli, KummerRM5Endomorphism, DLPBarriers
```

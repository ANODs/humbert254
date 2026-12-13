//! # `libh7`: Genus-3 Cubic-RM Hilbert Modular Threefold $\mathcal{H}_7$ in Safe Rust
//!
//! Zero external crates. `#![forbid(unsafe_code)]`.
//!
//! ## Modules
//! - [`field`]: Generic constant-limb CIOS Montgomery prime fields $\mathbb{F}_p$ and
//!   quadratic extensions $\mathbb{F}_{p^2} = \mathbb{F}_p[i]/(i^2 + 1)$ ($p \equiv 3 \pmod 4$).
//! - [`o7`]: Exact arithmetic in $\mathcal{O}_7^+ = \mathbb{Z}[\alpha]$
//!   ($\alpha^3 + \alpha^2 - 2\alpha - 1 = 0$), norm, trace, Galois action $\sigma(\alpha) = \alpha^2 - 2$,
//!   unimodular Gram $G$, norm-Euclidean division ($Q_0(s - a) \le 3/4$), symmetric Cholesky
//!   $\Phi_7^{\mathrm{orth}} \in \mathrm{Sym}_3(\mathbb{Z})$, and $\mathbb{F}_8 = \mathcal{O}_7^+/(2)$
//!   symplectic $135 \to 9$ kernel map.
//! - [`quartic`]: Smooth plane quartic $Q_{E,T} \subset \mathbb{P}^2$, $9$-term bidegree-$(2,1)$
//!   correspondence $\Phi_7(Z; W)$, universal antisymmetric quartic-preservation syzygy,
//!   catalecticant, Cartier–Manin matrix, and Hasse–Weil maximal seed $p = 29$.
//! - [`theta_h7`]: Exact degree-$10$ defining polynomials $P_0, P_1, P_2$ ($49$ terms each) and
//!   $F_1, F_2, F_3, F_4$ with $S_0 = P_G H_8$, fast $\mathcal{H}_7$-membership tests,
//!   and $O(1)$ WHT-$16$ sign-resolution $(2,2,2)$-isogeny step over generic `FieldExt2`.
//! - [`klpt`]: Cubic $\mathcal{O}_7^+$-KLPT helpers, exact Voronoi cell of $\Lambda_3 = \sigma(\mathcal{O}_7^+)$
//!   ($14$ facets, covering radius $R_3^2 = 53/28$), $\mathcal{O}_7^+[i]$ Voronoi-Euclidean Cornacchia
//!   with zero unit obstruction, quaternion arithmetic in $B_p = (-1, -p / F_7)$, and ideal reduction.
//! - [`kani6d`]: WHT-$64$ 6D-Kani ($\mathbb{P}^{63}$) doubling, generic $(2^6)$-isogeny step,
//!   WHT-$4096$ splitting detection ($784/2080$ vanishing even thetas), product extraction,
//!   and full pure-$\mathbb{P}^7$ 6D-Kani verification diamond.

#![forbid(unsafe_code)]

pub mod field;
pub mod kani6d;
pub mod klpt;
pub mod o7;
pub mod quartic;
pub mod theta_h7;

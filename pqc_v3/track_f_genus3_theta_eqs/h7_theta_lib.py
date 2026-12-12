"""
Reusable 60-digit library for canonical H_7 Hilbert modular theta-nulls
and symmetries in P^7 (u_0..u_7) and in the 36 even theta-nulls.
"""

import itertools
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 60

PI = mp.pi
ALPHAS_MP = [2 * mp.cos(2 * PI * k / 7) for k in (1, 2, 3)]
DELTA7_MP = [a**2 + 3*a + 4 for a in ALPHAS_MP]

A_ALPHA = np.array([
    [0, 0,  1],
    [1, 0,  2],
    [0, 1, -1],
], dtype=int)

G_GRAM = np.array([
    [ 1, -1,  2],
    [-1,  2, -3],
    [ 2, -3,  6],
], dtype=int)

G_INV = np.array([
    [ 3,  0, -1],
    [ 0,  2,  1],
    [-1,  1,  1],
], dtype=int)

U_GAL = np.array([
    [-1,  0, -2],
    [-1,  2, -3],
    [ 0,  1, -1],
], dtype=int)

M_EMB_MP = [[ALPHAS_MP[k]**j / mp.sqrt(DELTA7_MP[k]) for j in range(3)] for k in range(3)]

# F_8 basis {1, alpha, alpha^2}: idx = a0 + 2*a1 + 4*a2
BITS3_F8 = [(idx & 1, (idx >> 1) & 1, (idx >> 2) & 1) for idx in range(8)]

EVEN_CHARS = [
    (a, b) for a in BITS3_F8 for b in BITS3_F8
    if (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % 2 == 0
]
assert len(EVEN_CHARS) == 36

# Exact verified symmetries on u_0..u_7:
PERM_ALPHA = [BITS3_F8.index(tuple((A_ALPHA @ np.array(a)) % 2)) for a in BITS3_F8]
PERM_GAL   = [BITS3_F8.index(tuple((U_GAL   @ np.array(a)) % 2)) for a in BITS3_F8]
PERM_G     = [BITS3_F8.index(tuple((G_GRAM  @ np.array(a)) % 2)) for a in BITS3_F8]

B_BASIS = [G_GRAM, G_GRAM @ A_ALPHA, G_GRAM @ (A_ALPHA @ A_ALPHA)]
Q_MOD4 = np.array([
    [int(np.array(a) @ B @ np.array(a)) % 4 for a in BITS3_F8]
    for B in B_BASIS
], dtype=int)

# 8x8 Walsh-Hadamard matrix indexed by BITS3_F8
H8_INT = np.array([
    [(-1)**(a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) for b in BITS3_F8]
    for a in BITS3_F8
], dtype=int)

def tau_from_z_mp(z):
    tau = [[mp.mpc(0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            s = sum(M_EMB_MP[k][i] * M_EMB_MP[k][j] * z[k] for k in range(3))
            tau[i][j] = s
            tau[j][i] = s
    return tau

def enumerate_ellipsoid_3d(Y_float, bound, shift):
    """Enumerate all integer vectors n in Z^3 with (n + shift)^T Y (n + shift) <= bound."""
    L = np.linalg.cholesky(Y_float)
    R = L.T  # upper triangular, R^T R = Y
    s0, s1, s2 = shift
    B = bound * 1.03
    pts = []
    r2_lim = math.sqrt(B) / R[2, 2]
    for n2 in range(math.ceil(-r2_lim - s2), math.floor(r2_lim - s2) + 1):
        x2 = n2 + s2
        rem2 = B - (R[2, 2] * x2)**2
        if rem2 < 0:
            continue
        r1_lim = math.sqrt(rem2) / R[1, 1]
        c1 = -(R[1, 2] * x2) / R[1, 1]
        for n1 in range(math.ceil(c1 - r1_lim - s1), math.floor(c1 + r1_lim - s1) + 1):
            x1 = n1 + s1
            rem1 = rem2 - (R[1, 1] * x1 + R[1, 2] * x2)**2
            if rem1 < 0:
                continue
            r0_lim = math.sqrt(rem1) / R[0, 0]
            c0 = -(R[0, 1] * x1 + R[0, 2] * x2) / R[0, 0]
            for n0 in range(math.ceil(c0 - r0_lim - s0), math.floor(c0 + r0_lim - s0) + 1):
                pts.append((n0, n1, n2))
    return pts

def eval_u8_mp(tau, cutoff_pi=42.0):
    """Evaluate u_a(tau) = theta[a/2; 0](0, 2*tau) for a in BITS3_F8."""
    Y2_f = np.array([[float(2 * mp.im(tau[i][j])) for j in range(3)] for i in range(3)])
    ip = mp.mpc(0, 1) * PI
    c00, c01, c02 = ip * 2*tau[0][0], ip * 4*tau[0][1], ip * 4*tau[0][2]
    c11, c12, c22 = ip * 2*tau[1][1], ip * 4*tau[1][2], ip * 2*tau[2][2]
    u = []
    for a in BITS3_F8:
        pts = enumerate_ellipsoid_3d(Y2_f, cutoff_pi, (0.5*a[0], 0.5*a[1], 0.5*a[2]))
        s0, s1, s2 = mp.mpf('0.5')*a[0], mp.mpf('0.5')*a[1], mp.mpf('0.5')*a[2]
        tot = mp.mpc(0)
        for n0, n1, n2 in pts:
            m0, m1, m2 = n0 + s0, n1 + s1, n2 + s2
            ex = c00*m0*m0 + c11*m1*m1 + c22*m2*m2 + c01*m0*m1 + c02*m0*m2 + c12*m1*m2
            tot += mp.exp(ex)
        u.append(tot)
    return u

def eval_u8_fast(tau_np, cutoff_pi=14.0):
    """Fast float64/complex128 evaluator for u_a(tau) = theta[a/2; 0](0, 2*tau) (~1e-16 accuracy)."""
    Y2_f = 2.0 * tau_np.imag
    t2 = 2.0 * tau_np
    u = np.zeros(8, dtype=np.complex128)
    for idx, a in enumerate(BITS3_F8):
        pts = enumerate_ellipsoid_3d(Y2_f, cutoff_pi, (0.5*a[0], 0.5*a[1], 0.5*a[2]))
        arr = np.array(pts, dtype=np.float64) + 0.5 * np.array(a, dtype=np.float64)[None, :]
        q = np.einsum('ni,ij,nj->n', arr, t2, arr)
        u[idx] = np.sum(np.exp(1j * np.pi * q))
    return u

def eval_36_even_fast(tau_np, cutoff_pi=14.0):
    """Fast float64/complex128 evaluator for all 36 even theta-nulls theta[a/2; b/2](0, tau)."""
    Y_f = tau_np.imag
    res = np.zeros(36, dtype=np.complex128)
    char_to_idx = {ch: i for i, ch in enumerate(EVEN_CHARS)}
    for a in BITS3_F8:
        pts = enumerate_ellipsoid_3d(Y_f, cutoff_pi, (0.5*a[0], 0.5*a[1], 0.5*a[2]))
        n_arr = np.array(pts, dtype=np.int64)
        m_arr = n_arr.astype(np.float64) + 0.5 * np.array(a, dtype=np.float64)[None, :]
        q = np.einsum('ni,ij,nj->n', m_arr, tau_np, m_arr)
        terms = np.exp(1j * np.pi * q)
        for b in BITS3_F8:
            ab = a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
            if ab % 2 != 0:
                continue
            ab_half = ab // 2
            nb = n_arr[:, 0]*b[0] + n_arr[:, 1]*b[1] + n_arr[:, 2]*b[2]
            signs = np.where((nb + ab_half) & 1, -1.0, 1.0)
            res[char_to_idx[(a, b)]] = np.sum(signs * terms)
    return res

def eval_36_even_mp(tau, cutoff_pi=42.0):
    """60-digit mpmath evaluator for all 36 even theta-nulls theta[a/2; b/2](0, tau)."""
    Y_f = np.array([[float(mp.im(tau[i][j])) for j in range(3)] for i in range(3)])
    ip = mp.mpc(0, 1) * PI
    c00, c01, c02 = ip * tau[0][0], ip * 2*tau[0][1], ip * 2*tau[0][2]
    c11, c12, c22 = ip * tau[1][1], ip * 2*tau[1][2], ip * tau[2][2]
    char_to_idx = {ch: i for i, ch in enumerate(EVEN_CHARS)}
    res = [mp.mpc(0)] * 36
    for a in BITS3_F8:
        pts = enumerate_ellipsoid_3d(Y_f, cutoff_pi, (0.5*a[0], 0.5*a[1], 0.5*a[2]))
        s0, s1, s2 = mp.mpf('0.5')*a[0], mp.mpf('0.5')*a[1], mp.mpf('0.5')*a[2]
        even_bs = [b for b in BITS3_F8 if (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % 2 == 0]
        sums = {b: mp.mpc(0) for b in even_bs}
        for n0, n1, n2 in pts:
            m0, m1, m2 = n0 + s0, n1 + s1, n2 + s2
            ex = c00*m0*m0 + c11*m1*m1 + c22*m2*m2 + c01*m0*m1 + c02*m0*m2 + c12*m1*m2
            term = mp.exp(ex)
            for b in even_bs:
                ab_half = (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) // 2
                nb = n0*b[0] + n1*b[1] + n2*b[2]
                if (nb + ab_half) & 1:
                    sums[b] -= term
                else:
                    sums[b] += term
        for b, val in sums.items():
            res[char_to_idx[(a, b)]] = val
    return res

def tau_from_z_fast(z_np):
    ALPHAS_F = np.array([2*np.cos(2*np.pi*k/7) for k in (1, 2, 3)])
    DELTA7_F = ALPHAS_F**2 + 3*ALPHAS_F + 4
    M_F = np.array([[ALPHAS_F[k]**j / np.sqrt(DELTA7_F[k]) for j in range(3)] for k in range(3)])
    return M_F.T @ np.diag(z_np) @ M_F

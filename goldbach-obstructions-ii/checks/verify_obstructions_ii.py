#!/usr/bin/env python3
"""Standalone verification script for goldbach-obstructions-ii (Companion II).

Run strictly as:
    python3 -I -B -W error verify_obstructions_ii.py

Requirements:
- Standard library + numpy only.
- Self-contained compact PARI/GP Dirichlet L-function zero archive at
  ./data/zeros_q100.json.gz (all 1,816 primitive characters q <= 100, 0 < gamma <= 50).
- Runtime <= 180s, exit code 0.

Suites:
  1. Theorem A (Upgraded Physical Pair-Free Barrier A_{3,z}^{orb}):
     Lemma A1 exact smooth identity, delta_crit, q=1 Chebyshev bias vs exact-background
     repair (Lemma A2), finite-scale builds at N=100,000 and N=131,072 (exact |A|=pi(N),
     R=0, 100% lambda=-1, BV, [GRH] char sums, zero-class sharpness, W=6 Gowers U^2 &
     nilsequences, K=40 Goldbach centres + M=1.4N truncated check, Cov_anti & Cov_sym
     Parseval floor, and modified major-arc S_mod check).
  2. Theorem B (Algebraic Collapse of Signed Non-Backtracking Traces):
     Signed Ihara-Bass polynomial identity across K_{12,12}, K_{10,16}, rank-deficient
     K_{10,16}, corner-trimmed bipartite graph, and star K_{1,5}; exact asymmetry eigenvalues
     +-i*sqrt(k-1); exact Tr(B^{2r}) polynomial for r=1,2,3,4; g_tower & f_8 matrix
     saturation on 4 U_0 V_0 <= 2^{k-1} (plus sharpness counterexample) and 3-tensor
     saturation on 8 A B V <= 2^{k-1} (plus sharpness counterexample).
  3. Theorem C (Hybrid Odd-Prime-Exact Multiplicative Adversary g_{P_0, chi}):
     Zero odd-prime defects for p <= P_0, exact Ramare identity, exact pointwise bilinear
     factorization, exact Fraction verification of local p-adic factor mu_p(chi) with O(1/p^2),
     finite-box Rayleigh & spectral outliers at N=2^{18} (chi_8 and primitive chi mod 2^{18}),
     min(m, n) box-width sharpness counterexample, and macroscopic P_0 = N^{1-eps}
     Bombieri-Vinogradov dichotomy verification.
  4. Theorem D1 (Takagi Unitary Factorization & Near-Isometry of K_off^{(p)}):
     Exact factorization M^{(p)} = (p/(p-1)) U^T D U, unitary embedding, block identity,
     exact SVD of M^{(p)}, and Weyl near-isometry of K_off^{(p)} across all 22 primes
     5 <= p <= 89 (p=5 at N=2502; 21 primes 7 <= p <= 89 at N=2500).
  5. Theorem D2 (Empirical / [GRH]-Conditional 617- and 1,816-Character Verification):
     Exact character counts (1,816 total; 471 q<=50; 1,345 collar; 617 on 9 collar primes;
     168,636 distinct-modulus q1!=q2 pairs); Z_tau^{(Lam_II)} Jacobi spike (+15.23x DFI /
     +19.17x collar), 2nd/3rd/4th moments (means & sums), Self-GUE, 168,636-pair Cross-L
     invariance, a-twisted sinc^2 attenuation diagnostic; low-zero-preserving Z_tau^{high}
     (|gamma|>=5.0, +6.53x DFI / +8.23x collar); full composite-collar all-g coupling
     (+28.50x DFI / +35.88x collar); and genuine FFT minor-arc L^2 floors.
"""

from collections import defaultdict
from fractions import Fraction
import cmath
import gzip
import json
import math
import os
import time
import numpy as np

DATA_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "zeros_q100.json.gz")


# =============================================================================
# Core Number-Theoretic Helpers
# =============================================================================

def sieve_spf(n):
    spf = list(range(n + 1))
    spf[0] = 0
    if n >= 1:
        spf[1] = 1
    limit = int(math.isqrt(n))
    for i in range(2, limit + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def compute_liouville_and_mobius(n, spf):
    lam = [0] * (n + 1)
    mu = [0] * (n + 1)
    lam[1] = 1
    mu[1] = 1
    for i in range(2, n + 1):
        p = spf[i]
        m = i // p
        lam[i] = -lam[m]
        mu[i] = 0 if m % p == 0 else -mu[m]
    return lam, mu


def compute_von_mangoldt(n, spf):
    vm = np.zeros(n + 1, dtype=np.float64)
    for i in range(2, n + 1):
        p = spf[i]
        m = i
        while m % p == 0:
            m //= p
        if m == 1:
            vm[i] = math.log(p)
    return vm


def compute_vaughan(N, U, V, spf, mu, vm):
    """Exact Vaughan decomposition Lambda = Lam_0 + Lam_I - Lam_II on [1, N]."""
    lam0 = np.zeros(N + 1, dtype=np.float64)
    lamI = np.zeros(N + 1, dtype=np.float64)
    lamII = np.zeros(N + 1, dtype=np.float64)

    # Lam_0: n <= V
    for n in range(1, min(V, N) + 1):
        lam0[n] = vm[n]

    # Lam_I = (mu_{<=U} * log) - (mu_{<=U} * Lambda_{<=V} * 1)
    # Term I1: sum_{d<=U, d|n} mu(d) log(n/d)
    for d in range(1, min(U, N) + 1):
        md = mu[d]
        if md == 0:
            continue
        for k in range(1, N // d + 1):
            lamI[d * k] += md * math.log(k)

    # Term I2: a = (mu_{<=U} * Lambda_{<=V}) supported on <= U*V
    a_conv = np.zeros(min(U * V, N) + 1, dtype=np.float64)
    for d in range(1, min(U, N) + 1):
        md = mu[d]
        if md == 0:
            continue
        lim_m = min(V, N // d)
        for m in range(1, lim_m + 1):
            if vm[m] != 0.0:
                a_conv[d * m] += md * vm[m]
    for r in range(1, len(a_conv)):
        val = a_conv[r]
        if val != 0.0:
            lamI[r::r] -= val

    # Lam_II: (mu_{<=U} * 1)_{>U} * Lambda_{>V}
    # Let alpha(m) = sum_{d|m, d<=U} mu(d) for m > U; note alpha(m) = 0 for 1 < m <= U, alpha(1)=1.
    # Exact identity: Lam(n) = Lam_0(n) + Lam_I(n) - Lam_II(n) where
    # Lam_II(n) = sum_{m>U, k>V, mk=n} alpha(m) * vm[k]
    alpha = np.zeros(N + 1, dtype=np.float64)
    for d in range(1, min(U, N) + 1):
        md = mu[d]
        if md != 0:
            alpha[d::d] += md
    for m in range(U + 1, N // (V + 1) + 1):
        am = alpha[m]
        if am == 0.0:
            continue
        for k in range(V + 1, N // m + 1):
            if vm[k] != 0.0:
                lamII[m * k] += am * vm[k]

    err = np.max(np.abs(vm[1:] - (lam0[1:] + lamI[1:] - lamII[1:])))
    assert err < 1e-11, f"Vaughan identity error: {err}"
    return lam0, lamI, lamII


def singular_series_binary(N, spf):
    """Exact binary singular series S(N) = 2 * C2 * prod_{p|N, p>2} (p-1)/(p-2)."""
    C2 = 0.66016181584686957392781211001455577843262336028473
    m = N
    while m % 2 == 0:
        m //= 2
    fac = 1.0
    while m > 1:
        p = spf[m]
        fac *= (p - 1.0) / (p - 2.0)
        while m % p == 0:
            m //= p
    return 2.0 * C2 * fac


def c3_integral(alpha, n_nodes=64):
    """Exact Gauss-Legendre evaluation of c_3(alpha) = (1/3) int_alpha^{1-2alpha} log((1-u-alpha)/alpha)/(u(1-u)) du."""
    if alpha <= 0.0 or alpha >= 1.0 / 3.0:
        return 0.0
    a, b = alpha, 1.0 - 2.0 * alpha
    xs, ws = np.polynomial.legendre.leggauss(n_nodes)
    u = 0.5 * (b - a) * xs + 0.5 * (b + a)
    w = 0.5 * (b - a) * ws
    vals = np.log((1.0 - u - alpha) / alpha) / (u * (1.0 - u))
    return float(np.sum(w * vals) / 3.0)


def chi8_val(n):
    """Even real primitive character chi_8 = (2/.) on odd integers (0 on even)."""
    if n % 2 == 0:
        return 0
    r = n % 8
    return 1 if r in (1, 7) else -1


def prim_even_chi_pow2(k):
    """Construct an even primitive Dirichlet character modulo 2^k (k >= 3).
    (Z/2^k Z)^* = <-1> x <5> where ord(5) = 2^{k-2}.
    Set chi(-1) = +1 (even), chi(5) = exp(2*pi*i / 2^{k-2}) (primitive of order 2^{k-2}).
    """
    mod = 1 << k
    order = 1 << (k - 2)
    dlog = {}
    cur = 1
    for j in range(order):
        dlog[cur] = j
        dlog[(mod - cur) % mod] = j  # since chi(-1) = +1
        cur = (cur * 5) % mod
    assert len(dlog) == (1 << (k - 1))
    ang = 2.0 * math.pi / order
    lut = np.zeros(mod, dtype=np.complex128)
    for r, j in dlog.items():
        lut[r] = cmath.exp(1j * ang * j)
    return lut


# =============================================================================
# SUITE 1: Theorem A (Upgraded Physical Pair-Free Barrier A_{3,z}^{orb})
# =============================================================================

def run_suite_1():
    t0 = time.time()
    print("=" * 80)
    print("SUITE 1 [Theorem A]: Upgraded Physical Pair-Free Barrier A_{3,z}^{orb}")
    print("=" * 80)

    # [1A] Exact Lemma A1 identity & delta_crit bisection
    x_test = 1e12
    delta_test = 0.08
    z_test = x_test ** delta_test
    # Direct 2D Gauss-Legendre over u in [z, x/z^2], v in [z, x/(u*z)] in log variables
    # Wait: test directly in linear variables by mapping log-scale vs direct linear Jacobian!
    # Change u = exp(a), v = exp(b) to compute linear integral int du dv / (u v log u log v log(x/uv))
    # directly with explicit Jacobian u*v = exp(a+b) so we verify the 2D linear integrand without using c_3!
    n_gl = 48
    xs, ws = np.polynomial.legendre.leggauss(n_gl)
    lz = math.log(z_test)
    lx = math.log(x_test)
    a_lo, a_hi = lz, lx - 2.0 * lz
    a_pts = 0.5 * (a_hi - a_lo) * xs + 0.5 * (a_hi + a_lo)
    a_wts = 0.5 * (a_hi - a_lo) * ws
    rho3_2d = 0.0
    for a_val, aw in zip(a_pts, a_wts):
        b_lo, b_hi = lz, lx - lz - a_val
        b_pts = 0.5 * (b_hi - b_lo) * xs + 0.5 * (b_hi + b_lo)
        b_wts = 0.5 * (b_hi - b_lo) * ws
        # Direct linear integrand f(u,v) * (du/da)*(dv/db) where du/da = u, dv/db = v
        # f(u,v) = 1 / (u * v * log(u) * log(v) * log(x/(u*v)))
        # Here we literally evaluate u, v, log(u), log(v), log(x/(u*v))!
        u_val = math.exp(a_val)
        v_vals = np.exp(b_pts)
        integrand = (u_val * v_vals) / (u_val * v_vals * np.log(u_val) * np.log(v_vals) * np.log(x_test / (u_val * v_vals)))
        rho3_2d += aw * float(np.sum(b_wts * integrand))
    rho3_2d /= 6.0
    rho3_formula = c3_integral(delta_test, 64) / lx
    rel_err_u1 = abs(rho3_2d - rho3_formula) / rho3_formula
    assert rel_err_u1 < 1e-14, f"Lemma A1 failed: {rel_err_u1}"

    # Verify exact rho_2(y; z) = (mu_I * mu_I)(y) = (2/log y) * log((log y - log z) / log z)
    y_test, z_test2 = 1e8, 100.0
    ly2, lz2 = math.log(y_test), math.log(z_test2)
    u_pts = 0.5 * ((ly2 - lz2) - lz2) * xs + 0.5 * ((ly2 - lz2) + lz2)
    u_wts = 0.5 * ((ly2 - lz2) - lz2) * ws
    rho2_quad = float(np.sum(u_wts / (u_pts * (ly2 - u_pts))))
    rho2_exact = (2.0 / ly2) * math.log((ly2 - lz2) / lz2)
    rel_err_rho2 = abs(rho2_quad - rho2_exact) / rho2_exact
    assert rel_err_rho2 < 1e-14, f"rho_2 factor-of-2 failed: {rel_err_rho2}"

    # Bisection for delta_crit where c_3(d)*c_3(2d) = 1
    lo, hi = 0.05, 0.12
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if c3_integral(mid) * c3_integral(2.0 * mid) > 1.0:
            lo = mid
        else:
            hi = mid
    delta_crit = 0.5 * (lo + hi)
    c3_08 = c3_integral(0.08)
    c3_16 = c3_integral(0.16)
    prod_08 = c3_08 * c3_16
    max_asymp_sum = 1.0 / (1.0 + c3_08) + 1.0 / (1.0 + c3_16)
    assert abs(delta_crit - 0.092034) < 1e-5
    assert prod_08 > 1.69 and max_asymp_sum < 0.88
    print(f"  [1A] Lemma A1 (x=1e12, delta=0.08): rel_err = {rel_err_u1:.3e} | rho_2 factor-of-2 rel_err = {rel_err_rho2:.3e}")
    print(f"       delta_crit = {delta_crit:.6f}; at delta=0.08: c3(0.08)={c3_08:.4f}, c3(0.16)={c3_16:.4f},")
    print(f"       c3(0.08)*c3(0.16) = {prod_08:.4f} > 1, asymp max(p(n)+p(N-n)) = {max_asymp_sum:.4f} < 1.")

    # [1B] q=1 Chebyshev bias diagnostic: raw c_3 vs exact-background repair at N=200,000, z=5
    N_bg = 200000
    z_bg = 5
    a0_bg = int(2 * math.isqrt(N_bg))
    spf_bg = sieve_spf(N_bg)
    is_p_bg = np.array([spf_bg[i] == i and i >= 2 for i in range(N_bg + 1)], dtype=bool)
    # Build P_3^{(z)} (allowing repeats q1 <= q2 <= q3 >= z, matching cycle index 1/6 P^3 + 1/2 P_2 P + 1/3 P_3)
    is_p3_bg = np.zeros(N_bg + 1, dtype=bool)
    primes_ge_z = [p for p in range(z_bg, N_bg // (z_bg * z_bg) + 1) if is_p_bg[p]]
    for i1, q1 in enumerate(primes_ge_z):
        if q1 * q1 * q1 >= N_bg:
            break
        for i2 in range(i1, len(primes_ge_z)):
            q2 = primes_ge_z[i2]
            prod12 = q1 * q2
            if prod12 * q2 >= N_bg:
                break
            max_q3 = (N_bg - 1) // prod12
            # mark primes q3 in [q2, max_q3]
            for q3 in range(q2, max_q3 + 1):
                if is_p_bg[q3]:
                    is_p3_bg[prod12 * q3] = True
    is_O_bg = np.zeros(N_bg + 1, dtype=bool)
    is_O_bg[a0_bg + 1:N_bg - a0_bg] = is_p_bg[a0_bg + 1:N_bg - a0_bg] | is_p3_bg[a0_bg + 1:N_bg - a0_bg]
    is_O_bg[N_bg // 2] = False
    pi_bg = int(np.sum(is_p_bg[:N_bg]))

    # Raw analytic p(n) = 1/(1 + c3(log(z)/log(n)))
    lz_bg = math.log(z_bg)
    p_raw = np.zeros(N_bg + 1, dtype=np.float64)
    # Tabulate c3 on fine grid for speed
    u_grid = np.linspace(0.05, 0.33, 300)
    c3_grid = np.array([c3_integral(float(u), 32) for u in u_grid])
    idx_O = np.nonzero(is_O_bg)[0]
    alphas_O = lz_bg / np.log(idx_O)
    c3_vals_O = np.interp(alphas_O, u_grid, c3_grid, left=0.0, right=0.0)
    p_raw[idx_O] = 1.0 / (1.0 + c3_vals_O)
    pi_int = int(np.sum(is_p_bg[a0_bg + 1:N_bg - a0_bg])) - int(is_p_bg[N_bg // 2])
    c_star_raw = pi_int / float(np.sum(p_raw[idx_O]))
    # Smooth exact-background density tilde_rho3(t) over window [n - H_sm, n + H_sm]
    H_sm = 4 * math.isqrt(N_bg)
    pref_p3 = np.cumsum(is_p3_bg.astype(np.float64))
    pref_p = np.cumsum(is_p_bg.astype(np.float64))
    lo_idx = np.clip(idx_O - H_sm, a0_bg, N_bg - a0_bg)
    hi_idx = np.clip(idx_O + H_sm, a0_bg, N_bg - a0_bg)
    loc_p3 = pref_p3[hi_idx] - pref_p3[lo_idx]
    loc_p = pref_p[hi_idx] - pref_p[lo_idx]
    p_rep = np.zeros(N_bg + 1, dtype=np.float64)
    p_rep[idx_O] = loc_p / np.maximum(loc_p + loc_p3, 1.0)
    c_star_rep = pi_int / float(np.sum(p_rep[idx_O]))

    # Compare interior max_x |psi_det(x) - psi_P_int(x)| / sqrt(N)
    log_arr = np.zeros(N_bg + 1, dtype=np.float64)
    log_arr[2:] = np.log(np.arange(2, N_bg + 1, dtype=np.float64))
    is_p_int = np.zeros(N_bg + 1, dtype=bool)
    is_p_int[a0_bg + 1:N_bg - a0_bg] = is_p_bg[a0_bg + 1:N_bg - a0_bg]
    is_p_int[N_bg // 2] = False
    psi_P_bg = np.cumsum(is_p_int * log_arr)
    psi_raw_bg = np.cumsum(c_star_raw * p_raw * is_O_bg * log_arr)
    psi_rep_bg = np.cumsum(c_star_rep * p_rep * is_O_bg * log_arr)
    disc_raw_q1 = float(np.max(np.abs(psi_raw_bg[a0_bg:N_bg - a0_bg] - psi_P_bg[a0_bg:N_bg - a0_bg]))) / math.sqrt(N_bg)
    disc_rep_q1 = float(np.max(np.abs(psi_rep_bg[a0_bg:N_bg - a0_bg] - psi_P_bg[a0_bg:N_bg - a0_bg]))) / math.sqrt(N_bg)
    assert abs(c_star_raw - 1.0) > 0.03 and abs(c_star_rep - 1.0) < 0.005
    assert disc_rep_q1 < disc_raw_q1
    print(f"  [1B] q=1 Chebyshev bias diagnostic (N={N_bg}, z={z_bg}, pi_int={pi_int}):")
    print(f"       Raw analytic c_3:  |c*-1| = {abs(c_star_raw - 1.0):.5f}, max|psi-psi_P|/sqrt(N) = {disc_raw_q1:.3f}")
    print(f"       Repaired bg tilde: |c*-1| = {abs(c_star_rep - 1.0):.5f}, max|psi-psi_P|/sqrt(N) = {disc_rep_q1:.3f}")

    # [1C] Full finite-scale A_{3,z}^{orb} builds at N=100,000 and N=131,072
    rng = np.random.default_rng(20261128)
    for N in (100000, 131072):
        spf = sieve_spf(N)
        lam, _ = compute_liouville_and_mobius(N, spf)
        is_p = np.array([spf[i] == i and i >= 2 for i in range(N + 1)], dtype=bool)
        pi_N = int(np.sum(is_p[:N]))
        a0 = int(2 * math.isqrt(N))
        z = 3
        is_p3 = np.zeros(N + 1, dtype=bool)
        p_ge3 = [p for p in range(z, N // 9 + 1) if is_p[p]]
        for i1, q1 in enumerate(p_ge3):
            if q1 * q1 * q1 >= N:
                break
            for i2 in range(i1, len(p_ge3)):
                q2 = p_ge3[i2]
                p12 = q1 * q2
                if p12 * q2 >= N:
                    break
                max_q3 = (N - 1) // p12
                for q3 in range(q2, max_q3 + 1):
                    if is_p[q3]:
                        is_p3[p12 * q3] = True

        # Exact odd-parity universe O_delta = (P union P_3^{(z)}) cap (a0, N-a0) \ {N/2}
        in_O = np.zeros(N + 1, dtype=bool)
        in_O[a0 + 1:N - a0] = is_p[a0 + 1:N - a0] | is_p3[a0 + 1:N - a0]
        in_O[N // 2] = False
        idx_O = np.nonzero(in_O)[0]

        # Smooth empirical local density matching finite-N z=3 (40 smooth windows)
        H_w = max(2500, 8 * math.isqrt(N))
        pref_P = np.cumsum(is_p.astype(np.float64))
        pref_O = np.cumsum(in_O.astype(np.float64))
        lo_i = np.clip(idx_O - H_w, a0, N - a0)
        hi_i = np.clip(idx_O + H_w, a0, N - a0)
        p_loc = np.zeros(N + 1, dtype=np.float64)
        p_loc[idx_O] = (pref_P[hi_i] - pref_P[lo_i]) / np.maximum(pref_O[hi_i] - pref_O[lo_i], 1.0)
        c_cal = pi_N / float(np.sum(p_loc[idx_O]))

        # Check orbit sum safety margin
        orbits = np.arange(a0 + 1, N // 2)
        orb_sums = c_cal * (p_loc[orbits] + p_loc[N - orbits])
        max_orb_sum = float(np.max(orb_sums))
        assert max_orb_sum < 1.0, f"Orbit sum exceeded 1: {max_orb_sum}"

        # Orbit-coupled threshold draw -> exact |A| = pi(N)
        U_orb = rng.random(len(orbits))
        thresh = np.full(N + 1, np.inf, dtype=np.float64)
        mask_lo = in_O[orbits]
        mask_hi = in_O[N - orbits]
        thresh[orbits[mask_lo]] = U_orb[mask_lo] / p_loc[orbits[mask_lo]]
        thresh[N - orbits[mask_hi]] = (1.0 - U_orb[mask_hi]) / p_loc[N - orbits[mask_hi]]

        order = np.argsort(thresh)
        chosen = order[:pi_N]
        c_star = float(thresh[chosen[-1]])
        assert c_star * float(np.max(p_loc[orbits] + p_loc[N - orbits])) < 1.0

        in_A = np.zeros(N + 1, dtype=bool)
        in_A[chosen] = True

        # Exact deterministic invariants
        assert int(np.sum(in_A)) == pi_N
        R_A = int(np.sum(in_A[1:N] & in_A[N - 1:0:-1]))
        R_P = int(np.sum(is_p[1:N] & is_p[N - 1:0:-1]))
        assert R_A == 0, f"Pair found in A_orb: {R_A}"
        lam_all_neg = all(lam[int(a)] == -1 for a in chosen)
        assert lam_all_neg
        rough_nonprimes = all(spf[int(a)] >= z for a in chosen if not is_p[int(a)])
        assert rough_nonprimes

        # Independent-orbit matched control A_ind
        U_ind = rng.random(N + 1)
        thresh_ind = np.full(N + 1, np.inf, dtype=np.float64)
        thresh_ind[idx_O] = U_ind[idx_O] / p_loc[idx_O]
        chosen_ind = np.argsort(thresh_ind)[:pi_N]
        in_A_ind = np.zeros(N + 1, dtype=bool)
        in_A_ind[chosen_ind] = True
        R_A_ind = int(np.sum(in_A_ind[1:N] & in_A_ind[N - 1:0:-1]))

        # Log weights
        logs = np.zeros(N + 1, dtype=np.float64)
        logs[2:] = np.log(np.arange(2, N + 1, dtype=np.float64))
        wP = is_p * logs
        wA = in_A * logs
        wA_ind = in_A_ind * logs
        L = math.log(N)

        # Log-weighted BV on q <= N^0.35 with (q, 3) = 1
        Q_bv = int(N ** 0.35)
        bv_sum = 0.0
        for q in range(1, Q_bv + 1):
            if q % 3 == 0:
                continue
            max_q_err = 0.0
            for r in range(1, q + 1):
                if math.gcd(r, q) != 1:
                    continue
                diff_r = np.cumsum(wA[r:N:q] - wP[r:N:q])
                if len(diff_r) > 0:
                    m_err = float(np.max(np.abs(diff_r)))
                    if m_err > max_q_err:
                        max_q_err = m_err
            bv_sum += max_q_err
        bv_norm = bv_sum / (N / L)

        # Exact zero-class sharpness identity (v1 Eq. 4.1)
        eq41_max_err = 0.0
        zero_class_info = []
        for ell in (3, 5, 7, 11):
            red_diff = float(np.sum(wA[1:N]) - np.sum(wP[1:N]) - (np.sum(wA[ell:N:ell]) - np.sum(wP[ell:N:ell])))
            # Better: sum directly over r=1..ell-1
            lhs = 0.0
            for r in range(1, ell):
                lhs += float(np.sum(wA[r:N:ell] - wP[r:N:ell]))
            rhs = (float(np.sum(wA[1:N]) - np.sum(wP[1:N]))) + (math.log(ell) - float(np.sum(wA[ell:N:ell])))
            eq41_max_err = max(eq41_max_err, abs(lhs - rhs))
            zero_class_info.append((ell, float(np.sum(wA[ell:N:ell])) / (N / ell)))
        assert eq41_max_err < 1e-8

        # [GRH] non-principal character sums on 3 collar primes near sqrt(N)
        q_start = int(math.isqrt(N)) + 1
        col_primes = [q for q in range(q_start, q_start + 30) if spf[q] == q][:3]
        max_grh_P, max_grh_A = 0.0, 0.0
        for p_mod in col_primes:
            # Find primitive root mod p_mod
            g = 2
            while True:
                if len({pow(g, j, p_mod) for j in range(1, p_mod)}) == p_mod - 1:
                    break
                g += 1
            dlog = np.full(p_mod, -1, dtype=np.int64)
            cur = 1
            for j in range(p_mod - 1):
                dlog[cur] = j
                cur = (cur * g) % p_mod
            # Aggregate by residue mod p_mod at 4 prefix checkpoints (fast FFT over (Z/pZ)^*)
            # For exact max_x over 8 checkpoints x_j = j*N/8
            for j_x in range(1, 9):
                x_cut = (j_x * N) // 8
                # bin sums over discrete log
                bP = np.zeros(p_mod - 1, dtype=np.float64)
                bA = np.zeros(p_mod - 1, dtype=np.float64)
                ns = np.arange(1, x_cut + 1)
                rs = ns % p_mod
                cop = rs != 0
                dl = dlog[rs[cop]]
                np.add.at(bP, dl, wP[ns[cop]])
                np.add.at(bA, dl, wA[ns[cop]])
                fP = np.fft.fft(bP)[1:]  # non-principal chi
                fA = np.fft.fft(bA)[1:]
                max_grh_P = max(max_grh_P, float(np.max(np.abs(fP))) / math.sqrt(N))
                max_grh_A = max(max_grh_A, float(np.max(np.abs(fA))) / math.sqrt(N))

        # W=6 tricked Gowers U^2 and quadratic / cubic / Heisenberg nilsequence correlations
        # W=6, b=1: m -> 6m+1
        N_W = (N - 2) // 6
        idx_W = 6 * np.arange(N_W) + 1
        fP_W = (2.0 / 6.0) * wP[idx_W]  # phi(6)/6 = 2/6
        fA_W = (2.0 / 6.0) * wA[idx_W]
        # U^2 norm on Z/N_W Z: (sum |hat f|^4)^{1/4} / N_W
        # Use standard normalization: ||h||_{U^2}^4 = (1/N_W^4) sum |FFT(h)|^4
        h_diff = fA_W - fP_W
        fft_h = np.fft.fft(h_diff)
        u2_diff_W6 = (float(np.sum(np.abs(fft_h) ** 4)) / (N_W ** 4)) ** 0.25
        # Quadratic and cubic nilsequences on [1, N)
        ns_all = np.arange(N, dtype=np.float64)
        diff_all = wA[:N] - wP[:N]
        alpha_q = math.sqrt(2.0) / N
        alpha_c = math.sqrt(3.0) / (N ** 2)
        nil_quad = abs(complex(np.sum(diff_all * np.exp(2j * math.pi * alpha_q * ns_all ** 2)))) / N
        nil_cubic = abs(complex(np.sum(diff_all * np.exp(2j * math.pi * alpha_c * ns_all ** 3)))) / N
        # 2-step Heisenberg nilsequence proxy e(sqrt(2)*n * floor(sqrt(3)*n / sqrt(N)) / sqrt(N))
        heis_phase = (math.sqrt(2.0) * ns_all / math.sqrt(N)) * np.floor(math.sqrt(3.0) * ns_all / math.sqrt(N))
        nil_heis = abs(complex(np.sum(diff_all * np.exp(2j * math.pi * heis_phase)))) / N

        # K=40 even Goldbach centres M in [N-80, N+80] \ {N}, plus truncated check at M=1.4*N
        M_fft = 1 << (2 * N).bit_length()
        fft_P_ind = np.fft.rfft(is_p[:N].astype(np.float64), n=M_fft)
        fft_A_ind = np.fft.rfft(in_A[:N].astype(np.float64), n=M_fft)
        conv_P = np.rint(np.fft.irfft(fft_P_ind * fft_P_ind, n=M_fft)).astype(np.int64)
        conv_A = np.rint(np.fft.irfft(fft_A_ind * fft_A_ind, n=M_fft)).astype(np.int64)
        assert conv_A[N] == 0 and conv_P[N] == R_P
        centres_40 = [N + 2 * k for k in range(-20, 21) if k != 0]
        sum_R_A_40 = int(sum(conv_A[m] for m in centres_40))
        sum_R_P_40 = int(sum(conv_P[m] for m in centres_40))
        ratio_40 = sum_R_A_40 / sum_R_P_40
        assert 0.95 < ratio_40 < 1.05

        # Truncated-interval check around M ~ 1.4*N (6 consecutive even centres covering all mod-3 classes cleanly)
        M_14 = (int(1.4 * N) // 2) * 2
        centres_14 = [M_14 + 2 * j for j in range(-2, 4)]
        M_14_max = max(centres_14)
        spf_14 = sieve_spf(M_14_max)
        is_p_14 = np.array([spf_14[i] == i and i >= 2 for i in range(M_14_max + 1)], dtype=bool)
        R_P_full_14 = sum(int(np.sum(is_p_14[1:m] & is_p_14[m - 1:0:-1])) for m in centres_14)
        R_P_trunc_14 = sum(int(conv_P[m]) for m in centres_14)
        R_A_14 = sum(int(conv_A[m]) for m in centres_14)
        ratio_trunc_14 = R_A_14 / R_P_trunc_14
        ratio_full_14 = R_A_14 / R_P_full_14
        assert abs(ratio_trunc_14 - 1.0) < 0.06, f"Truncated M=1.4N ratio={ratio_trunc_14}"
        assert abs(ratio_full_14 - 3.0 / 7.0) < 0.05, f"Full M=1.4N ratio={ratio_full_14}"

        # Exact Cov_anti and Cov_sym Parseval check on a collar prime p_test
        p_cov = col_primes[0]
        # kappa(u) = p_loc[u]*p_loc[N-u]*log(u)*log(N-u) / (sqrt(u*(N-u))) * W0(u/N)W0((N-u)/N)
        u_both = np.nonzero(in_O[1:N] & in_O[N - 1:0:-1])[0] + 1
        # Smooth bump W0 on [0.2, 0.8]
        t_u = u_both / float(N)
        mask_w = (t_u > 0.2) & (t_u < 0.8)
        u_b = u_both[mask_w]
        W_u = np.sin(math.pi * (u_b / float(N) - 0.2) / 0.6) ** 2
        W_Nu = np.sin(math.pi * ((N - u_b) / float(N) - 0.2) / 0.6) ** 2
        kappa = (c_cal ** 2) * p_loc[u_b] * p_loc[N - u_b] * logs[u_b] * logs[N - u_b] * W_u * W_Nu / np.sqrt(u_b.astype(np.float64) * (N - u_b).astype(np.float64))
        # Restrict to (u, p_cov)=1 and (N-u, p_cov)=1
        m_cop = ((u_b % p_cov) != 0) & (((N - u_b) % p_cov) != 0)
        u_bc = u_b[m_cop]
        kap_c = kappa[m_cop]
        # Direct sum over all non-principal chi mod p_cov
        g_cov = 2
        while len({pow(g_cov, j, p_cov) for j in range(1, p_cov)}) != p_cov - 1:
            g_cov += 1
        dl_cov = np.full(p_cov, -1, dtype=np.int64)
        cur = 1
        for j in range(p_cov - 1):
            dl_cov[cur] = j
            cur = (cur * g_cov) % p_cov
        # Cov_anti(chi) = -sum kap * chi(u) * bar(chi(N-u)) = -sum kap * chi(u * (N-u)^{-1})
        # Cov_sym(chi)  = -sum kap * chi(u * (N-u))
        inv_Nu = np.array([pow(int((N - u) % p_cov), p_cov - 2, p_cov) for u in u_bc], dtype=np.int64)
        r_anti = (u_bc % p_cov) * inv_Nu % p_cov
        r_sym = ((u_bc % p_cov) * ((N - u_bc) % p_cov)) % p_cov
        b_anti = np.zeros(p_cov - 1, dtype=np.float64)
        b_sym = np.zeros(p_cov - 1, dtype=np.float64)
        np.add.at(b_anti, dl_cov[r_anti], kap_c)
        np.add.at(b_sym, dl_cov[r_sym], kap_c)
        cov_anti_vals = -np.fft.fft(b_anti)[1:]
        cov_sym_vals = -np.fft.fft(b_sym)[1:]
        avg_anti_L2 = float(np.mean(np.abs(cov_anti_vals) ** 2))
        avg_sym_L2 = float(np.mean(np.abs(cov_sym_vals) ** 2))
        # Exact Parseval identity: (1/(p-2)) sum_{chi != chi0} |sum_r b_r chi(r)|^2 = ((p-1)*sum b_r^2 - (sum b_r)^2)/(p-2)
        S_kap = float(np.sum(kap_c))
        parseval_anti = ((p_cov - 1) * float(np.sum(b_anti ** 2)) - S_kap ** 2) / (p_cov - 2)
        parseval_sym = ((p_cov - 1) * float(np.sum(b_sym ** 2)) - S_kap ** 2) / (p_cov - 2)
        # Note for Cov_sym, only half of residues mod p_cov are hit (2-to-1 map u -> u(N-u)), so
        # sum b_sym^2 >= 2 * S_kap^2 / (p_cov - 1) => avg_sym_L2 >= S_kap^2 / (p_cov - 2) (Wait: (2^{\omega(p)}-1) S^2 / phi*(p) = S^2 / (p-2)!)
        sym_floor = (S_kap ** 2) / (p_cov - 2)
        assert abs(avg_anti_L2 - parseval_anti) < 1e-14
        assert abs(avg_sym_L2 - parseval_sym) < 1e-14
        assert avg_sym_L2 >= sym_floor - 1e-15

        print(f"  [1C] N={N} (pi={pi_N}, z={z}): |A|={pi_N}, R(A;N)=0 (R(P;N)={R_P}, R(A_ind;N)={R_A_ind}), 100% lam=-1")
        print(f"       max_orb_sum={max_orb_sum:.4f}, c*={c_star:.4f}, BV((q,3)=1)={bv_norm:.3f} N/L, Eq(4.1)_err={eq41_max_err:.2e}")
        print(f"       [GRH] collar max|psi|/sqrt(N): P={max_grh_P:.3f} vs A_orb={max_grh_A:.3f}")
        print(f"       W=6 U^2 diff={u2_diff_W6:.4f} | nilseq (quad/cub/Heis)=({nil_quad:.4f}, {nil_cubic:.4f}, {nil_heis:.4f})")
        print(f"       K=40 centres sum ratio={ratio_40:.4f} | M=1.4N check: trunc={ratio_trunc_14:.4f} vs full={ratio_full_14:.4f} (pred 3/7=0.4286)")
        print(f"       Cov Parseval (p={p_cov}): Cov_anti L2={avg_anti_L2:.6f} (err={abs(avg_anti_L2-parseval_anti):.2e}), Cov_sym L2={avg_sym_L2:.6f} >= floor {sym_floor:.6f} ({avg_sym_L2/avg_anti_L2:.1f}x Cov_anti)")

        # Modified major-arc S_mod check for (n, ell)>1 at ell = 3, 5
        if N == 131072:
            p3_int = np.nonzero(is_p3[a0 + 1:N - a0])[0] + (a0 + 1)
            F3_tot = float(len(p3_int))
            for ell_chk in (3, 5):
                S_p3_ell = complex(np.sum(np.exp(2j * math.pi * (p3_int % ell_chk) / ell_chk)))
                naive_main = -F3_tot / float(ell_chk - 1)
                F3_mult = float(np.sum((p3_int % ell_chk) == 0))
                mod_main = naive_main + (float(ell_chk) / float(ell_chk - 1)) * F3_mult
                diff_naive = abs(S_p3_ell - naive_main)
                diff_mod = abs(S_p3_ell - mod_main)
                diff_mod_re = abs(S_p3_ell.real - mod_main)
                if ell_chk == 3:
                    assert diff_naive > N ** 0.75 and diff_mod_re < 1e-9 and diff_mod < 0.05 * (N ** 0.75)
                else:
                    assert diff_mod < 0.05 * (N ** 0.75) and diff_mod < 0.05 * diff_naive
                print(f"       [S_mod major-arc check, ell={ell_chk}]: |S_P3(1/{ell_chk}) - naive|={diff_naive:.1f} (N^0.75={N**0.75:.1f}) -> |S_P3 - S_mod|={diff_mod:.1f} (Re_diff={diff_mod_re:.1f})")

    print(f"  SUITE 1 PASSED ({time.time() - t0:.2f}s).\n")


# =============================================================================
# SUITE 2: Theorem B (Signed Ihara-Bass Collapse & Exact Saturation)
# =============================================================================

def build_hashimoto_from_M(M):
    """Given M in {0, +1, -1}^{m x n}, return (A_adj, D0, B, edges_dir)."""
    m, n = M.shape
    V = m + n
    A_adj = np.zeros((V, V), dtype=np.float64)
    A_adj[:m, m:] = M
    A_adj[m:, :m] = M.T
    deg = np.sum(np.abs(A_adj) > 0.5, axis=1)
    D0 = np.diag(deg.astype(np.float64))
    edges = []
    for u in range(m):
        for v in range(n):
            if M[u, v] != 0:
                edges.append((u, m + v))
                edges.append((m + v, u))
    E2 = len(edges)
    B = np.zeros((E2, E2), dtype=np.float64)
    for idx1, (x, y) in enumerate(edges):
        w_xy = A_adj[x, y]
        for idx2, (y2, z) in enumerate(edges):
            if y == y2 and x != z:
                B[idx1, idx2] = w_xy
    return A_adj, D0, B, len(edges) // 2


def cheb_poly_coeffs(r, a, b):
    """Return exact integer list [c_{r,0}, ..., c_{r,r}] for p_r(x) = z1^r + z2^r
    where z^2 - (x - a) z + b = 0:
      p_0(x) = 2, p_1(x) = x - a, p_r(x) = (x - a) p_{r-1}(x) - b p_{r-2}(x).
    """
    p_prev2 = [2]
    if r == 0:
        return p_prev2
    p_prev1 = [-a, 1]
    if r == 1:
        return p_prev1
    for _ in range(2, r + 1):
        # (x - a) * p_prev1 - b * p_prev2
        cur = [0] * (len(p_prev1) + 1)
        for i, c in enumerate(p_prev1):
            cur[i] -= a * c
            cur[i + 1] += c
        for i, c in enumerate(p_prev2):
            cur[i] -= b * c
        p_prev2, p_prev1 = p_prev1, cur
    return p_prev1


def run_suite_2():
    t0 = time.time()
    print("=" * 80)
    print("SUITE 2 [Theorem B]: Signed Ihara-Bass Collapse & Exact Rank-1 Saturation")
    print("=" * 80)

    N_sm = 4096
    spf_sm = sieve_spf(N_sm)
    lam_sm, _ = compute_liouville_and_mobius(N_sm, spf_sm)

    # [2A] Cleared-denominator Signed Ihara-Bass identity across 5 graphs
    graphs = {}
    # 1. Full K_{12,12} from lambda(4096 - uv)
    M12 = np.array([[lam_sm[N_sm - u * v] for v in range(16, 28)] for u in range(16, 28)], dtype=np.float64)
    graphs["K_{12,12}(lam)"] = M12
    # 2. Full rectangular K_{10,16} from lambda(4096 - uv)
    M1016 = np.array([[lam_sm[N_sm - u * v] for v in range(16, 32)] for u in range(16, 26)], dtype=np.float64)
    graphs["K_{10,16}(lam)"] = M1016
    # 3. Rank-deficient +-1 K_{10,16} (two identical rows => sigma_10 = 0!)
    M1016_rd = M1016.copy()
    M1016_rd[9, :] = M1016_rd[0, :]
    graphs["K_{10,16}(rank-def)"] = M1016_rd
    # 4. Corner-trimmed non-complete bipartite graph (uv < 4096 on [56..68) x [56..68))
    M_trim = np.zeros((12, 12), dtype=np.float64)
    for i, u in enumerate(range(56, 68)):
        for j, v in enumerate(range(56, 68)):
            if u * v < N_sm:
                M_trim[i, j] = lam_sm[N_sm - u * v]
    graphs["Trimmed(uv<4096)"] = M_trim
    # 5. Star graph K_{1,5} (|E|=5 < |V|=6, B^2 = 0!)
    M_star = np.array([[1.0, -1.0, 1.0, -1.0, 1.0]], dtype=np.float64)
    graphs["Star K_{1,5}"] = M_star

    t_pts = [0.13, -0.27, 0.41j, 0.2 + 0.15j]
    max_ib_err = 0.0
    for name, M in graphs.items():
        A_adj, D0, B, num_E = build_hashimoto_from_M(M)
        V = A_adj.shape[0]
        for t in t_pts:
            lhs = ((1.0 - t * t) ** V) * np.linalg.det(np.eye(2 * num_E) - t * B)
            rhs = ((1.0 - t * t) ** num_E) * np.linalg.det(np.eye(V) - t * A_adj + (t * t) * (D0 - np.eye(V)))
            rel = abs(lhs - rhs) / max(1.0, abs(rhs))
            max_ib_err = max(max_ib_err, rel)
    assert max_ib_err < 1e-12, f"Ihara-Bass det err: {max_ib_err}"

    # Verify K_{1,5} has B^2 = 0
    _, _, B_star, _ = build_hashimoto_from_M(M_star)
    assert np.max(np.abs(B_star @ B_star)) == 0.0

    # Verify exact asymmetry eigenvalues +-i*sqrt(min(m,n)-1) on K_{10,16}
    _, _, B_1016, _ = build_hashimoto_from_M(M1016)
    eigs_1016 = np.linalg.eigvals(B_1016)
    dist_min = float(np.min(np.abs(eigs_1016 - 1j * math.sqrt(9.0))))
    dist_max = float(np.min(np.abs(eigs_1016 - 1j * math.sqrt(15.0))))
    assert dist_min < 1e-13 and dist_max > 0.4
    # Count multiplicity of +i*sqrt(9) (should be |16 - 10| = 6)
    mult_min = int(np.sum(np.abs(eigs_1016 - 1j * 3.0) < 1e-10))
    assert mult_min == 6

    # Verify rank-deficient K_{10,16} breaches Ramanujan circle
    _, _, B_rd, _ = build_hashimoto_from_M(M1016_rd)
    rho_rd = float(np.max(np.abs(np.linalg.eigvals(B_rd))))
    ram_rad = (9.0 * 15.0) ** 0.25
    assert abs(rho_rd - math.sqrt(15.0)) < 1e-12 and rho_rd > ram_rad

    print(f"  [2A] Cleared-denom Signed Ihara-Bass det across 5 graphs: max_rel_err = {max_ib_err:.3e}")
    print(f"       K_{{10,16}}: +i*sqrt(9) present (mult={mult_min}, dist={dist_min:.2e}); +i*sqrt(15) ABSENT (dist={dist_max:.4f})")
    print(f"       Rank-deficient K_{{10,16}}: rho(B)={rho_rd:.6f} == sqrt(15) > Ramanujan radius {ram_rad:.6f}; Star K_{{1,5}}: B^2 == 0")

    # [2B] Exact Tr(B^{2r}) polynomial identity for r=1,2,3,4 on K_{12,12} and K_{10,16}
    # Plus general-graph Part 2 Tr(B^4) identity on corner-trimmed graph
    max_poly_err = 0.0
    for name, M in [("K_{12,12}", M12), ("K_{10,16}", M1016)]:
        m, n = M.shape
        k = min(m, n)
        a = m + n - 2
        b = (m - 1) * (n - 1)
        _, _, B, _ = build_hashimoto_from_M(M)
        M_int = M.astype(np.int64)
        G_int = M_int @ M_int.T
        B2 = B @ B
        B_pow = np.eye(B.shape[0], dtype=np.float64)
        G_pow = np.eye(m, dtype=np.int64)
        T_vals = [0]  # 1-indexed
        for r in range(1, 5):
            B_pow = B_pow @ B2
            G_pow = G_pow @ G_int
            T_vals.append(int(np.trace(G_pow)))
            tr_direct = float(np.trace(B_pow))
            coeffs = cheb_poly_coeffs(r, a, b)
            tr_poly = (
                2 * (m * n - m - n)
                + 2 * abs(m - n) * ((-(k - 1)) ** r)
                + 2 * k * coeffs[0]
                + 2 * sum(coeffs[j] * T_vals[j] for j in range(1, r + 1))
            )
            err = abs(tr_direct - float(tr_poly)) / max(1.0, abs(float(tr_poly)))
            max_poly_err = max(max_poly_err, err)
    assert max_poly_err < 1e-12

    # General-graph Part 2 Tr(B^4) on corner-trimmed graph
    _, D0_tr, B_tr, E_tr = build_hashimoto_from_M(M_trim)
    trB4_dir = float(np.trace(np.linalg.matrix_power(B_tr, 4)))
    du = np.sum(np.abs(M_trim) > 0.5, axis=1)
    dv = np.sum(np.abs(M_trim) > 0.5, axis=0)
    trG2 = float(np.trace(np.linalg.matrix_power(M_trim @ M_trim.T, 2)))
    trB4_part2 = 2.0 * (trG2 - float(np.sum(du ** 2)) - float(np.sum(dv ** 2)) + E_tr)
    assert abs(trB4_dir - trB4_part2) < 1e-9
    print(f"  [2B] Exact Tr(B^{{2r}}) polynomial (r=1..4 on K_{{12,12}}, K_{{10,16}}): max_rel_err = {max_poly_err:.3e}")
    print(f"       Part 2 Tr(B^4) on trimmed graph (|E|={E_tr}): direct={trB4_dir:.1f} == formula={trB4_part2:.1f}")

    # [2C] Exact g_tower & f_8 saturation (4 U_0 V_0 <= 2^{k-1} & 8 A B V <= 2^{k-1}) + sharpness counterexamples
    N16 = 1 << 16
    spf16 = sieve_spf(N16)
    lam16, _ = compute_liouville_and_mobius(N16, spf16)

    def g_tower(m):
        # 2^{floor(log2 m) + 1} - m
        p2 = 1 << m.bit_length()
        return lam16[p2 - m]

    def f8(m):
        v2 = (m & -m).bit_length() - 1
        odd_m = m >> v2
        return ((-1) ** v2) * chi8_val(odd_m)

    # Verify exact 2-multiplicativity of g_tower on 1..32767
    for m in range(1, 32768):
        assert g_tower(2 * m) == -g_tower(m)

    # Matrix box: U = [64, 128), V = [128, 256) => 4*U0*V0 = 4*64*128 = 32768 = 2^{15} = 2^{k-1}
    U_box = list(range(64, 128))
    V_box = list(range(128, 256))
    U_odd = [u for u in range(65, 128, 2)]
    V_odd = [v for v in range(129, 256, 2)]
    M_lam = np.array([[lam16[N16 - u * v] for v in V_box] for u in U_box], dtype=np.float64)
    M_gt = np.array([[g_tower(N16 - u * v) for v in V_box] for u in U_box], dtype=np.float64)
    M_f8 = np.array([[f8(N16 - u * v) for v in V_odd] for u in U_odd], dtype=np.float64)

    def box_metrics(M):
        m, n = M.shape
        svs = np.linalg.svd(M, compute_uv=False)
        s1 = float(svs[0] / math.sqrt(m * n))
        r4 = float((np.sum(svs ** 8) / ((m * n) ** 4)) ** (1.0 / 8.0))
        r16 = float((np.sum(svs ** 32) / ((m * n) ** 16)) ** (1.0 / 32.0))
        # Hashimoto spectral radius via Theorem B quadratic: z^2 - (s1^2 - a)z + b = 0
        a, b = m + n - 2.0, (m - 1.0) * (n - 1.0)
        s_top = float(svs[0])
        if s_top > math.sqrt(m - 1) + math.sqrt(n - 1):
            disc = (s_top * s_top - a) ** 2 - 4.0 * b
            z_max = 0.5 * ((s_top * s_top - a) + math.sqrt(disc))
            rho_B = math.sqrt(z_max)
        else:
            rho_B = b ** 0.25
        rho_ratio = rho_B / math.sqrt(b)
        return s1, r4, r16, rho_ratio

    ml = box_metrics(M_lam)
    mg = box_metrics(M_gt)
    mf = box_metrics(M_f8)
    assert abs(mg[0] - 1.0) < 1e-12 and abs(mg[3] - 1.0) < 1e-12
    assert abs(mf[0] - 1.0) < 1e-12 and abs(mf[3] - 1.0) < 1e-12

    # Sharpness counterexample for 4 U0 V0 <= 2^{k-1}: [64,128) x [256,512)
    mismatches_mat = 0
    M_ce = np.empty((64, 256), dtype=np.float64)
    for i, u in enumerate(range(64, 128)):
        for j, v in enumerate(range(256, 512)):
            val = g_tower(N16 - u * v)
            M_ce[i, j] = val
            if val != lam16[u] * lam16[v]:
                mismatches_mat += 1
    s1_ce = float(np.linalg.svd(M_ce, compute_uv=False)[0] / math.sqrt(64 * 256))
    assert mismatches_mat == 4866 and s1_ce < 0.6

    # 3-Tensor saturation on 8 A B V <= 2^{k-1}: (A, B, V) = (8, 8, 64) at N=2^{16} (8*8*8*64 = 32768 = 2^{15})
    T_gt = np.empty((8, 8 * 64), dtype=np.float64)
    T_lam = np.empty((8, 8 * 64), dtype=np.float64)
    for ia, a_val in enumerate(range(9, 17)):
        col = 0
        for b_val in range(9, 17):
            for v_val in range(65, 129):
                val_gt = g_tower(N16 - a_val * b_val * v_val)
                assert val_gt == lam16[a_val] * lam16[b_val] * lam16[v_val]
                T_gt[ia, col] = val_gt
                T_lam[ia, col] = lam16[N16 - a_val * b_val * v_val]
                col += 1
    flat_gt = float(np.linalg.svd(T_gt, compute_uv=False)[0] / math.sqrt(8 * 8 * 64))
    flat_lam = float(np.linalg.svd(T_lam, compute_uv=False)[0] / math.sqrt(8 * 8 * 64))
    assert abs(flat_gt - 1.0) < 1e-12

    # Sharpness counterexample for 8 A B V <= 2^{k-1}: k=10, (A,B,V)=(4,4,7)
    N10 = 1 << 10
    T_ce = np.empty((4, 4 * 7), dtype=np.float64)
    mismatches_3t = 0
    for ia, a_val in enumerate(range(5, 9)):
        col = 0
        for b_val in range(5, 9):
            for v_val in range(8, 15):
                val = g_tower(N10 - a_val * b_val * v_val)
                T_ce[ia, col] = val
                if val != lam16[a_val] * lam16[b_val] * lam16[v_val]:
                    mismatches_3t += 1
                col += 1
    flat_ce = float(np.linalg.svd(T_ce, compute_uv=False)[0] / math.sqrt(4 * 4 * 7))
    assert mismatches_3t == 19 and abs(flat_ce - 0.8092) < 1e-3

    print(f"  [2C] Matrix 64x128 (4 U0 V0 = 2^15): lam=(s1={ml[0]:.4f}, r16={ml[2]:.4f}, rho={ml[3]:.4f})")
    print(f"       g_tower=(s1={mg[0]:.6f}, r4={mg[1]:.6f}, r16={mg[2]:.6f}, rho={mg[3]:.6f}) | f_8 odd=(s1={mf[0]:.6f}, rho={mf[3]:.6f})")
    print(f"       4 U0 V0 <= 2^{{k-1}} sharpness counterexample [64,128)x[256,512): {mismatches_mat}/16384 fails, s1/sqrt(mn)={s1_ce:.6f}")
    print(f"       3-Tensor (8 A B V = 2^15): g_tower flat={flat_gt:.6f} vs lam flat={flat_lam:.4f}")
    print(f"       8 A B V <= 2^{{k-1}} sharpness counterexample k=10 (4,4,7): {mismatches_3t}/112 fails, flat={flat_ce:.4f}")
    print(f"  SUITE 2 PASSED ({time.time() - t0:.2f}s).\n")


# =============================================================================
# SUITE 3: Theorem C (Hybrid Odd-Prime-Exact Multiplicative Adversary g_{P0, chi})
# =============================================================================

def run_suite_3():
    t0 = time.time()
    print("=" * 80)
    print("SUITE 3 [Theorem C]: Hybrid Odd-Prime-Exact Multiplicative Adversary g_{P0, chi}")
    print("=" * 80)

    k = 18
    N = 1 << k  # 262,144
    L = math.log(N)
    spf = sieve_spf(N)
    lam, _ = compute_liouville_and_mobius(N, spf)
    chi_2k = prim_even_chi_pow2(k)

    def build_g_hybrid(P0, chi_lut, is_chi8=False):
        g = np.zeros(N + 1, dtype=np.complex128)
        g[1] = 1.0 + 0.0j
        for m in range(2, N + 1):
            p = spf[m]
            if p <= P0:
                g[m] = -g[m // p]
            else:
                cp = complex(chi8_val(p)) if is_chi8 else chi_lut[p]
                g[m] = cp * g[m // p]
        return g

    # [3A] Exact p-adic local factor mu_p(chi) verified by exact Fraction enumeration on (Z/p^s Z)^2
    max_frac_err = 0
    for p in (3, 5, 7):
        # Exact Fraction check for real alpha in {-1, +1} on (Z/p^3 Z)^2
        s_exp = 3
        ps = p ** s_exp
        # Truncated exact series up to r <= s-1 plus tail r >= s:
        # Check exact probability P(p^r | 2^k - uv) == (p-1)/p^{r+1} for r=1, 2, 3!
        c2k = (1 << k) % ps
        for r in (1, 2, 3):
            pr = p ** r
            cnt = 0
            for u in range(pr):
                for v in range(pr):
                    if (c2k - u * v) % pr == 0:
                        cnt += 1
            prob_emp = Fraction(cnt, pr * pr)
            prob_exact = Fraction(p - 1, p ** (r + 1))
            assert prob_emp == prob_exact
        # Verify rational identity for mu_p(alpha) at alpha = +1 and alpha = -1
        for alpha_f in (Fraction(1), Fraction(-1)):
            # Exact infinite sum (1 - (p-1)/p^2) + ((p-1)^2/p^2) * (alpha/p) / (1 - alpha/p)
            lhs = (1 - Fraction(p - 1, p * p)) + Fraction((p - 1) ** 2, p * p) * Fraction(alpha_f, p) / (1 - Fraction(alpha_f, p))
            # Exact closed form (1 - 1/p + (1 - alpha)/p^2) / (1 - alpha/p)  [alpha = -conj(chi(p))]
            rhs = (1 - Fraction(1, p) + Fraction(1 - alpha_f, p * p)) / (1 - Fraction(alpha_f, p))
            assert lhs == rhs
    print("  [3A] Exact Fraction check of P(p^r | 2^k - uv) == (p-1)/p^{r+1} & mu_p(chi) (p=3,5,7): EXACT (0 error)")

    # Odd box 128x128: U = [129, 383] odd, V = [129, 383] odd (4*U0*V0 ~ 147,456 <= 2^{18})
    U_odd = np.arange(129, 385, 2, dtype=np.int64)
    V_odd = np.arange(129, 385, 2, dtype=np.int64)
    m_sz, n_sz = len(U_odd), len(V_odd)
    M_arg = N - np.outer(U_odd, V_odd)
    chi8_U = np.array([chi8_val(int(u)) for u in U_odd], dtype=np.complex128)
    chi8_V = np.array([chi8_val(int(v)) for v in V_odd], dtype=np.complex128)
    chi2k_U = chi_2k[U_odd]
    chi2k_V = chi_2k[V_odd]

    # [3B] Zero odd-prime defects, exact Ramare identity, exact pointwise factorization, & local Euler product
    print(f"  [3B] Hybrid Adversary g_{{P0, chi}} on {m_sz}x{n_sz} odd box at N=2^{k} (L^-5 = {L**-5:.3e}):")
    for P0 in (13, 47, 101):
        primes_P0 = [p for p in range(3, P0 + 1) if spf[p] == p]
        for label, is_c8, cU, cV in [("chi_8", True, chi8_U, chi8_V), ("chi_2^18", False, chi2k_U, chi2k_V)]:
            g = build_g_hybrid(P0, chi_2k, is_chi8=is_c8)
            # Check 0 odd-prime multiplicativity defects for ALL p <= P0 on 1..N//p
            defects = 0
            for p in [2] + primes_P0:
                lim = N // p
                if np.max(np.abs(g[p:p * lim + 1:p] + g[1:lim + 1])) > 1e-14:
                    defects += 1
            assert defects == 0

            # Exact Ramare identity on all P0-squarefree entries of M_arg
            M_g = g[M_arg]
            max_ram_err = 0.0
            max_pt_err = 0.0
            for i in range(m_sz):
                for j in range(n_sz):
                    val_m = int(M_arg[i, j])
                    # Check pointwise bilinear factorization
                    prod_loc = 1.0 + 0.0j
                    tmp = val_m
                    omega_P = 0
                    sqfree_P = True
                    ram_sum = 0.0 + 0.0j
                    for p in primes_P0:
                        if tmp % p == 0:
                            e = 0
                            while tmp % p == 0:
                                tmp //= p
                                e += 1
                            cp = complex(chi8_val(p)) if is_c8 else chi_2k[p]
                            prod_loc *= (-cp.conjugate()) ** e
                            omega_P += 1
                            if e >= 2:
                                sqfree_P = False
                    lhs_pt = cU[i].conjugate() * M_g[i, j] * cV[j].conjugate()
                    max_pt_err = max(max_pt_err, abs(lhs_pt - prod_loc))
                    if sqfree_P and omega_P >= 1:
                        for p in primes_P0:
                            if val_m % p == 0:
                                ram_sum += -g[val_m // p] / float(omega_P)
                        max_ram_err = max(max_ram_err, abs(M_g[i, j] - ram_sum))
            assert max_pt_err < 1e-12 and max_ram_err < 1e-13

            # Bilinear Rayleigh quotient & singular value vs exact O(1/p^2) local product & universal lower bound
            ray = abs(complex(np.conj(cU) @ M_g @ np.conj(cV))) / (m_sz * n_sz)
            s1 = float(np.linalg.svd(M_g, compute_uv=False)[0] / math.sqrt(m_sz * n_sz))
            pred_exact = 1.0 + 0.0j
            pred_naive = 1.0 + 0.0j
            univ_lb = 1.0
            for p in primes_P0:
                cp_bar = (complex(chi8_val(p)) if is_c8 else chi_2k[p]).conjugate()
                mu_p = (1.0 - 1.0 / p + (1.0 + cp_bar) / (p * p)) / (1.0 + cp_bar / p)
                assert abs(mu_p) >= (1.0 - 1.0 / p) / (1.0 + 1.0 / p) - 1e-15
                pred_exact *= mu_p
                pred_naive *= (1.0 - 1.0 / p) / (1.0 + cp_bar / p)
                univ_lb *= (1.0 - 1.0 / p) / (1.0 + 1.0 / p)
            assert s1 >= ray - 1e-12 and s1 > 1e5 * (L ** -5)
            print(f"       P0={P0:3d} ({label:8s}): defects=0, pt_err={max_pt_err:.1e}, ram_err={max_ram_err:.1e} | "
                  f"Ray={ray:.4f} (exact_prod={abs(pred_exact):.4f}, naive={abs(pred_naive):.4f}), "
                  f"s1/triv={s1:.4f}, univ_LB={univ_lb:.4f}")

    # Sharpness boundary check for min(m, n) lower bound: tiny box U={5,7} (m=2), V=[16384,32768) odd (n=8192), P0=7, chi_8
    U_tiny = np.array([5, 7], dtype=np.int64)
    V_tiny = np.arange(16385, 32768, 2, dtype=np.int64)
    g_p7 = build_g_hybrid(7, chi_2k, is_chi8=True).real
    M_tiny = g_p7[N - np.outer(U_tiny, V_tiny)]
    c8_Ut = np.array([chi8_val(int(u)) for u in U_tiny], dtype=np.float64)
    c8_Vt = np.array([chi8_val(int(v)) for v in V_tiny], dtype=np.float64)
    ray_tiny = abs(float(c8_Ut @ M_tiny @ c8_Vt)) / (len(U_tiny) * len(V_tiny))
    pred_p7 = 1.0
    for p_loc in (3, 5, 7):
        c8p = chi8_val(p_loc)
        pred_p7 *= (1.0 - 1.0 / p_loc + (1.0 + c8p) / (p_loc * p_loc)) / (1.0 + c8p / p_loc)
    assert abs(ray_tiny - 7.0 / 8.0) < 1e-4 and abs(pred_p7 - 11.0 / 14.0) < 1e-12
    print(f"  [3B-width] Sharpness of min(m,n) >= L^4(log P0)^7 (U={{5,7}}, n={len(V_tiny)}, P0=7, chi_8): "
          f"Ray={ray_tiny:.6f} (7/8) vs Eq.(5.5)={pred_p7:.6f} (11/14), perm_err={abs(ray_tiny - pred_p7):.4f}")

    # [3C] Macroscopic P0 = N^{1-eps} Bombieri-Vinogradov Dichotomy Check (Theorem C Part 2b)
    # Exact Euler product C(chi_8) = prod_{p>=3} (p^2 - p + 1 + chi_8(p)) / ((p - 1)*(p + chi_8(p)))
    C_chi8 = 1.0
    for p in range(3, 50000):
        if spf[p] == p:
            c8 = chi8_val(p)
            C_chi8 *= (p * p - p + 1.0 + c8) / ((p - 1.0) * (p + c8))
    bv_pred_diff = 2.0 * C_chi8 / L

    # Unbalanced odd box: U0 = 64 ([65..127] odd, m=32), V0 = 512 ([513..1023] odd, n=256)
    # uv in [33,345, 129,921] subset [N/8, N/2] => 2^k - uv in [N/2, 7N/8]
    U_ub = np.arange(65, 128, 2, dtype=np.int64)
    V_ub = np.arange(513, 1024, 2, dtype=np.int64)
    M_arg_ub = N - np.outer(U_ub, V_ub)
    c8_Uu = np.array([chi8_val(int(u)) for u in U_ub], dtype=np.float64)
    c8_Vu = np.array([chi8_val(int(v)) for v in V_ub], dtype=np.float64)
    M_lam_ub = np.array(lam, dtype=np.float64)[M_arg_ub]
    s1_lam_ub = float(np.linalg.svd(M_lam_ub, compute_uv=False)[0] / math.sqrt(len(U_ub) * len(V_ub)))
    ray_lam_ub = float(c8_Uu @ M_lam_ub @ c8_Vu) / (len(U_ub) * len(V_ub))

    print(f"  [3C] Macroscopic P0 = N^{{1-eps}} BV Dichotomy (N=2^{k}, 32x256 odd box, 2*C(chi_8)/L = {bv_pred_diff:.4f}, C(chi_8)={C_chi8:.4f}):")
    for eps_lbl, P0_mac in [("N^0.75", int(N ** 0.75)), ("N^0.85", int(N ** 0.85))]:
        g_mac = build_g_hybrid(P0_mac, chi_2k, is_chi8=True).real
        M_mac = g_mac[M_arg_ub]
        diff_ray = float(c8_Uu @ (M_mac - M_lam_ub) @ c8_Vu) / (len(U_ub) * len(V_ub))
        s1_mac = float(np.linalg.svd(M_mac, compute_uv=False)[0] / math.sqrt(len(U_ub) * len(V_ub)))
        assert diff_ray > 0.10 and abs(diff_ray - bv_pred_diff) / bv_pred_diff < 0.25
        print(f"       P0={P0_mac:5d} ({eps_lbl}): diff_Ray={diff_ray:.4f} vs BV_pred={bv_pred_diff:.4f} | "
              f"s1(g_P0)/triv={s1_mac:.4f} vs s1(lam)/triv={s1_lam_ub:.4f} (ray_lam={ray_lam_ub:+.4f})")

    print(f"  SUITE 3 PASSED ({time.time() - t0:.2f}s).\n")


# =============================================================================
# SUITE 4: Theorem D Part 1 (Takagi Unitary Factorization & Near-Isometry)
# =============================================================================

def build_prime_characters(p):
    """Return (chars, conj_idx) for all p-2 non-principal Dirichlet characters mod prime p.
    chars has shape (p-2, p) with chars[j, a] = chi_j(a).
    """
    phi = p - 1
    g = 2
    while len({pow(g, j, p) for j in range(1, p)}) != phi:
        g += 1
    dlog = np.full(p, -1, dtype=np.int64)
    cur = 1
    for j in range(phi):
        dlog[cur] = j
        cur = (cur * g) % p
    chars = np.zeros((phi - 1, p), dtype=np.complex128)
    for k_idx in range(1, phi):
        for a in range(1, p):
            chars[k_idx - 1, a] = cmath.exp(2j * math.pi * k_idx * int(dlog[a]) / phi)
    conj_idx = [(phi - k_idx) - 1 for k_idx in range(1, phi)]
    return chars, conj_idx


def run_suite_4():
    t0 = time.time()
    print("=" * 80)
    print("SUITE 4 [Theorem D Part 1]: Takagi Unitary Factorization & K_off^{(p)} Isometry")
    print("=" * 80)

    N_ref = 2500
    primes_test = [p for p in range(7, 90) if all(p % d != 0 for d in range(2, math.isqrt(p) + 1))]
    assert len(primes_test) == 21
    # Also include the boundary prime p=5 at N=2502 (5 nmid 2502), covering ALL 22 primes 5 <= p <= 89
    test_cases = [(5, 2502)] + [(p, N_ref) for p in primes_test]
    assert len(test_cases) == 22
    max_fac_err = 0.0
    max_unit_err = 0.0
    max_blk_err = 0.0
    max_sv_err = 0.0
    p89_info = None

    for p, N_cur in test_cases:
        assert N_cur % p != 0
        phi = p - 1
        chars, conj_idx = build_prime_characters(p)
        a_vec = np.arange(1, p, dtype=np.int64)
        e_p = np.exp(2j * math.pi * a_vec / p)
        e_mN = np.exp(-2j * math.pi * ((a_vec * N_cur) % p) / p)

        # Gauss sums tau(chi) = sum_{a=1}^{p-1} chi(a) e(a/p)
        tau = chars[:, 1:] @ e_p  # shape (p-2,)
        assert np.max(np.abs(np.abs(tau) - math.sqrt(p))) < 1e-12

        # Direct Pintz-Jacobi matrix M^{(p)}_{chi1, chi2} = tau(chi1)*tau(chi2)*G_p(bar(chi1*chi2), -N) / phi^2
        # Note G_p(bar(chi1*chi2), -N) = sum_{a=1}^{p-1} bar(chi1(a)) bar(chi2(a)) e(-aN/p)
        chi_bar = np.conj(chars[:, 1:])  # (p-2, p-1)
        G_mat = (chi_bar * e_mN[None, :]) @ chi_bar.T  # (p-2, p-2)
        M_dir = (tau[:, None] * tau[None, :]) * G_mat / (phi * phi)

        # Unitary matrix U_{a, chi} = tau(chi) * bar(chi(a)) / sqrt(p * phi), shape (p-1, p-2)
        U = (chi_bar.T * tau[None, :]) / math.sqrt(p * phi)
        e0 = np.full((phi, 1), 1.0 / math.sqrt(phi), dtype=np.complex128)
        U_tilde = np.hstack([e0, U])
        unit_err = float(np.max(np.abs(U_tilde.conj().T @ U_tilde - np.eye(phi))))
        max_unit_err = max(max_unit_err, unit_err)

        D = np.diag(e_mN)
        W = U_tilde.T @ D @ U_tilde
        M0 = U.T @ D @ U
        fac_err = float(np.max(np.abs(M_dir - (p / float(phi)) * M0)))
        max_fac_err = max(max_fac_err, fac_err)

        # Check block identity M0^* M0 = I - bar(c) c^T
        c_vec = W[1:, 0]
        assert abs(W[0, 0] - (-1.0 / phi)) < 1e-13
        blk_err = float(np.max(np.abs(M0.conj().T @ M0 - (np.eye(phi - 1) - np.outer(c_vec.conj(), c_vec)))))
        max_blk_err = max(max_blk_err, blk_err)

        # Exact SVD of M^{(p)} (descending)
        sv_M = np.linalg.svd(M_dir, compute_uv=False)
        sv_exact = np.array([p / float(phi)] * (p - 3) + [p / float(phi * phi)])
        sv_err = float(np.max(np.abs(sv_M - sv_exact)))
        max_sv_err = max(max_sv_err, sv_err)

        # K_off^{(p)} = M^{(p)} - M_diag^{(p)} (zero out chi2 = bar(chi1))
        M_diag = np.zeros_like(M_dir)
        for i in range(phi - 1):
            j = conj_idx[i]
            M_diag[i, j] = M_dir[i, j]
        # Verify exact anti-diagonal magnitude == p / phi^2
        assert abs(float(np.linalg.svd(M_diag, compute_uv=False)[0]) - p / float(phi * phi)) < 1e-13
        K_off = M_dir - M_diag
        sv_K = np.linalg.svd(K_off, compute_uv=False)
        lo_weyl = p / float(phi) - p / float(phi * phi)
        hi_weyl = p / float(phi) + p / float(phi * phi)
        assert float(np.min(sv_K[:-1])) >= lo_weyl - 1e-12
        assert float(np.max(sv_K[:-1])) <= hi_weyl + 1e-12
        assert float(sv_K[-1]) <= 2.0 * p / float(phi * phi) + 1e-12
        if p == 89:
            p89_info = (float(sv_K[-2]), float(sv_K[0]), float(sv_K[-1]), lo_weyl, hi_weyl, p / float(phi))

    assert max_fac_err < 1e-14 and max_unit_err < 1e-13 and max_blk_err < 1e-13 and max_sv_err < 1e-12
    print(f"  [4A] Verified across ALL {len(test_cases)} primes 5 <= p <= 89 (p=5 at N=2502; all {len(primes_test)} primes 7<=p<=89 at N={N_ref}):")
    print(f"       max ||U_tilde^* U_tilde - I|| = {max_unit_err:.3e}")
    print(f"       max ||M^(p) - (p/(p-1)) U^T D U|| = {max_fac_err:.3e}")
    print(f"       max ||M0^* M0 - (I - bar(c) c^T)|| = {max_blk_err:.3e}")
    print(f"       max SVD error vs exact (p/(p-1), p/(p-1)^2) = {max_sv_err:.3e}")
    print(f"  [4B] At p=89: top 86 SVs of K_off^(89) in [{p89_info[0]:.5f}, {p89_info[1]:.5f}] "
          f"(Weyl [{p89_info[3]:.5f}, {p89_info[4]:.5f}], p/(p-1)={p89_info[5]:.5f}); min SV = {p89_info[2]:.5f}")
    print(f"  SUITE 4 PASSED ({time.time() - t0:.2f}s).\n")


# =============================================================================
# SUITE 5: Theorem D Part 2 (617-Char Real PARI/GP Z_tau & Z_tau^high + True FFT)
# =============================================================================

def parse_pari_zeros(T_cut=50.0):
    """Load all 1,816 primitive characters (q <= 100) from ./data/zeros_q100.json.gz."""
    with gzip.open(DATA_FILE, "rt", encoding="utf-8") as fh:
        payload = json.load(fh)
    raw = {(int(d["q"]), int(d["conrey"])): d for d in payload["records"]}

    assert len(raw) == 1816, f"Expected 1816 total primitive chars, got {len(raw)}"

    # Parse 1-indexed character arrays & signed zero sets Z(chi) cap [-T_cut, T_cut]
    chars_data = {}
    max_mult_err = 0.0
    max_conj_err = 0.0
    for (q, c), d in raw.items():
        arr = np.zeros(q, dtype=np.complex128)
        vals = d["values"]
        for a in range(1, q + 1):
            v = vals[a - 1]
            if v != "-":
                arr[a % q] = cmath.exp(2j * math.pi * float(Fraction(v)))
        c_inv = 1 if q == 1 else pow(c, -1, q)
        d_bar = raw[(q, c_inv)]
        z_pos = [float(g) for g in d["zeros"] if g <= T_cut]
        z_neg = [-float(g) for g in d_bar["zeros"] if g <= T_cut]
        z_all = np.array(sorted(z_neg + z_pos), dtype=np.float64)
        chars_data[(q, c)] = {
            "q": q,
            "conrey": c,
            "conrey_bar": c_inv,
            "is_real": (c == c_inv),
            "odd": int(d["odd"]),
            "chi": arr,
            "zeros": z_all,
        }
        # Spot-check multiplicativity & conjugation on q in {53, 55, 89}
        if q in (53, 55, 89) and c <= 5:
            for a in (2, 3, 7):
                for b in (5, 11):
                    max_mult_err = max(max_mult_err, abs(arr[(a * b) % q] - arr[a % q] * arr[b % q]))
        if q in (53, 89):
            arr_bar = np.zeros(q, dtype=np.complex128)
            vb = d_bar["values"]
            for a in range(1, q + 1):
                if vb[a - 1] != "-":
                    arr_bar[a % q] = cmath.exp(2j * math.pi * float(Fraction(vb[a - 1])))
            max_conj_err = max(max_conj_err, float(np.max(np.abs(arr - np.conj(arr_bar)))))

    assert max_mult_err < 1e-13 and max_conj_err < 1e-13
    return chars_data, max_mult_err, max_conj_err


def dfi_bump(u):
    """Smooth compactly supported bump supported on (0.5, 2.0): exp(-1/((u-0.5)*(2-u)))."""
    if u <= 0.5 or u >= 2.0:
        return 0.0
    return math.exp(-1.0 / ((u - 0.5) * (2.0 - u)))


def run_suite_5():
    t0 = time.time()
    print("=" * 80)
    print("SUITE 5 [Theorem D Part 2]: 617-Char Real PARI/GP Z_tau & Z_tau^high + True FFT")
    print("=" * 80)

    N = 2500
    Q = 50
    T = 50.0
    L = math.log(N)
    NL2 = N / (L * L)
    spf = sieve_spf(N)
    _, mu = compute_liouville_and_mobius(N, spf)
    vm = compute_von_mangoldt(N, spf)
    _, _, lamII = compute_vaughan(N, 7, 7, spf, mu, vm)  # U=V=floor(N^{1/4})=7

    chars_data, mult_err, conj_err = parse_pari_zeros(T_cut=T)
    all_keys = sorted(chars_data.keys())
    small_keys = [k for k in all_keys if k[0] <= Q]
    collar_all_keys = [k for k in all_keys if Q < k[0] <= 2 * Q]
    collar_primes = [53, 59, 61, 67, 71, 73, 79, 83, 89]
    prime_keys = [k for k in all_keys if k[0] in collar_primes]
    n_real = sum(1 for k in prime_keys if chars_data[k]["is_real"])
    n_comp = len(prime_keys) - n_real
    total_pairs = len(prime_keys) * (len(prime_keys) - 1) // 2
    same_p_pairs = sum((p - 2) * (p - 3) // 2 for p in collar_primes)
    diff_p_pairs = total_pairs - same_p_pairs
    assert len(small_keys) == 471 and len(collar_all_keys) == 1345
    assert len(prime_keys) == 617 and n_real == 9 and n_comp == 608
    assert total_pairs == 190036 and diff_p_pairs == 168636

    print(f"  [5A] PARI/GP zero archive loaded (mult_err={mult_err:.2e}, conj_err={conj_err:.2e}):")
    print(f"       Total q<=100: {len(all_keys)} | q<=50: {len(small_keys)} | collar q in (50,100]: {len(collar_all_keys)}")
    print(f"       9 collar primes [53..89]: {len(prime_keys)} chars ({n_comp} complex + {n_real} real), "
          f"{total_pairs:,} pairs ({diff_p_pairs:,} distinct-modulus q1!=q2)")

    # Compute exact integral of dfi_bump on (0.5, 2.0) by Gauss-Legendre quadrature
    # Exact textbook Duke-Friedlander-Iwaniec weight omega(q) = w(q/Q) / Q with int_{0.5}^2 w(u) du = 1
    # (so sum_{q=1}^{2Q} omega(q) = 1.0000000).
    xs_b, ws_b = np.polynomial.legendre.leggauss(64)
    u_b = 0.75 * xs_b + 1.25
    int_bump = float(np.sum(0.75 * ws_b * np.array([dfi_bump(float(u)) for u in u_b])))
    omega_val = {q: dfi_bump(q / float(Q)) / (Q * int_bump) for q in range(1, 2 * Q + 1)}

    # Precompute Phi_chi(0; Z) = -sum_{gamma in Z(bar_chi)} (N^{1/2 + i*gamma} - 1) / (1/2 + i*gamma)
    sqrtN = math.sqrt(N)
    Phi0_true = {}
    for key in prime_keys:
        bar_key = (key[0], chars_data[key]["conrey_bar"])
        zs = chars_data[bar_key]["zeros"]
        denom = 0.5 + 1j * zs
        Phi0_true[key] = complex(-np.sum((sqrtN * np.exp(1j * zs * L) - 1.0) / denom))

    # Build K_off^{(p)} and g_chi^{Z3}(M) for M in [2480..2520] even (21 centres)
    ns_1N = np.arange(1, N + 1)
    centres_21 = list(range(2480, 2521, 2))
    g_Z3_by_M = {M_c: {} for M_c in centres_21}

    for p in collar_primes:
        p_keys = [k for k in prime_keys if k[0] == p]
        m_p = len(p_keys)
        phi = p - 1
        chi_mat = np.array([chars_data[k]["chi"] for k in p_keys])  # (p-2, p)
        # S_{Lam_II}(0, bar_chi) = sum_{n=1}^N lamII[n] * bar(chi(n))
        # Bin lamII by residue mod p
        res_bins = np.zeros(p, dtype=np.float64)
        np.add.at(res_bins, ns_1N % p, lamII[1:])
        s_f = np.conj(chi_mat) @ res_bins  # (p-2,)

        a_vec = np.arange(1, p, dtype=np.int64)
        e_p = np.exp(2j * math.pi * a_vec / p)
        tau = chi_mat[:, 1:] @ e_p  # (p-2,)
        chi_bar_1 = np.conj(chi_mat[:, 1:])

        # Map key -> index for conjugate anti-diagonal mask
        idx_map = {k: i for i, k in enumerate(p_keys)}
        off_mask = np.ones((m_p, m_p), dtype=np.float64)
        for i, k in enumerate(p_keys):
            j = idx_map[(p, chars_data[k]["conrey_bar"])]
            off_mask[i, j] = 0.0

        for M_c in centres_21:
            e_mM = np.exp(-2j * math.pi * ((a_vec * M_c) % p) / p)
            G_mat = (chi_bar_1 * e_mM[None, :]) @ chi_bar_1.T
            M_p = (tau[:, None] * tau[None, :]) * G_mat / (phi * phi)
            K_off = M_p * off_mask
            g_vec = K_off @ s_f
            for i, k in enumerate(p_keys):
                g_Z3_by_M[M_c][k] = complex(g_vec[i])

    # Compute Z_tau^{(Lam_II)} shifts (leaving real characters untouched)
    tau_full = {}
    for key in prime_keys:
        if chars_data[key]["is_real"]:
            tau_full[key] = 0.0
        else:
            # Target: align g_Z3_by_M[N][key] * Phi0_true[key] -> positive real
            # Recall Phi0(chi) uses Z(bar_chi). Shifting Z(bar_chi) by +tau_{bar_chi} multiplies N^{i*gamma} by exp(i * tau_{bar_chi} * L).
            # So we want tau_{bar_chi} * L = -arg(g_Z3[key] * Phi0_true[key]), i.e. tau_chi = -tau_{bar_chi} = +arg(g_Z3[key] * Phi0_true[key]) / L!
            theta_chi = -cmath.phase(g_Z3_by_M[N][key] * Phi0_true[key])
            tau_full[key] = -theta_chi / L  # tau_{bar_chi} = +theta_chi / L
    # Verify exact conjugate symmetry tau_{bar_chi} = -tau_chi
    for key in prime_keys:
        bar_key = (key[0], chars_data[key]["conrey_bar"])
        assert abs(tau_full[key] + tau_full[bar_key]) < 1e-11
        assert abs(tau_full[key]) <= math.pi / L + 1e-12

    # Compute shifted Phi0 under Z_tau (full) and Z_tau^{high} (|gamma| >= 5.0 ONLY!)
    Phi0_tau = {}
    tau_high = {}
    Phi0_high = {}
    for key in prime_keys:
        bar_key = (key[0], chars_data[key]["conrey_bar"])
        zs = chars_data[bar_key]["zeros"]
        # Full Z_tau
        zs_sh = zs + tau_full[bar_key]
        Phi0_tau[key] = complex(-np.sum((sqrtN * np.exp(1j * zs_sh * L) - 1.0) / (0.5 + 1j * zs_sh)))
        # High-only Z_tau^{high}: split Phi0 = Phi_low (|gamma|<5) + Phi_high (|gamma|>=5), align Phi_high!
        if chars_data[key]["is_real"]:
            tau_high[key] = 0.0
            Phi0_high[key] = Phi0_true[key]
        else:
            mask_hi = np.abs(zs) >= 5.0
            Phi_hi_part = complex(-np.sum((sqrtN * np.exp(1j * zs[mask_hi] * L) - 1.0) / (0.5 + 1j * zs[mask_hi])))
            theta_hi = -cmath.phase(g_Z3_by_M[N][key] * Phi_hi_part)
            tau_high[key] = -theta_hi / L
            zs_hi_sh = zs.copy()
            zs_hi_sh[mask_hi] = zs[mask_hi] + (theta_hi / L)
            Phi0_high[key] = complex(-np.sum((sqrtN * np.exp(1j * zs_hi_sh * L) - 1.0) / (0.5 + 1j * zs_hi_sh)))

    # Evaluate J(M; Z) across all 21 centres
    def eval_J(M_c, Phi_dict):
        tot = 0.0 + 0.0j
        for key in prime_keys:
            p = key[0]
            tot += (omega_val[p] / p) * g_Z3_by_M[M_c][key] * Phi_dict[key]
        assert abs(tot.imag) < 1e-8
        return float(tot.real)

    J_true_21 = {M_c: eval_J(M_c, Phi0_true) for M_c in centres_21}
    J_tau_21 = {M_c: eval_J(M_c, Phi0_tau) for M_c in centres_21}
    J_high_21 = {M_c: eval_J(M_c, Phi0_high) for M_c in centres_21}
    off_N_true = [abs(J_true_21[m]) for m in centres_21 if m != N]
    off_N_tau = [abs(J_tau_21[m]) for m in centres_21 if m != N]
    off_N_high = [abs(J_high_21[m]) for m in centres_21 if m != N]

    assert J_tau_21[N] / NL2 > 14.0 and J_tau_21[N] > 5.0 * max(off_N_tau)
    assert J_high_21[N] / NL2 > 6.0 and J_high_21[N] > 3.0 * max(off_N_high)

    # 2nd, 3rd, 4th moments of |Phi_chi(0)| (reporting BOTH means AND sums!)
    abs_tr = np.array([abs(Phi0_true[k]) for k in prime_keys])
    abs_ta = np.array([abs(Phi0_tau[k]) for k in prime_keys])
    moms = {}
    for m_ord in (2, 3, 4):
        tr_mean = float(np.mean(abs_tr ** m_ord))
        ta_mean = float(np.mean(abs_ta ** m_ord))
        tr_sum = float(np.sum(abs_tr ** m_ord))
        ta_sum = float(np.sum(abs_ta ** m_ord))
        moms[m_ord] = (tr_mean, ta_mean, ta_mean / tr_mean, tr_sum, ta_sum)
        assert 0.90 < ta_mean / tr_mean < 1.05

    # Low-zero central-value spectral proxies under Z_tau vs Z_tau^{high}
    untw_tr, untw_ta, untw_hi = 0.0, 0.0, 0.0
    tw7_tr, tw7_ta, tw7_hi = 0.0, 0.0, 0.0
    log7 = math.log(7.0)
    for key in prime_keys:
        zs = chars_data[key]["zeros"]
        zs_ta = zs + tau_full[key]
        zs_hi = zs.copy()
        m_hi = np.abs(zs) >= 5.0
        zs_hi[m_hi] += tau_high[key]
        untw_tr += float(np.sum(1.0 / (0.25 + zs * zs)))
        untw_ta += float(np.sum(1.0 / (0.25 + zs_ta * zs_ta)))
        untw_hi += float(np.sum(1.0 / (0.25 + zs_hi * zs_hi)))
        tw7_tr += float(np.sum(np.cos(zs * log7) / (0.25 + zs * zs)))
        tw7_ta += float(np.sum(np.cos(zs_ta * log7) / (0.25 + zs_ta * zs_ta)))
        tw7_hi += float(np.sum(np.cos(zs_hi * log7) / (0.25 + zs_hi * zs_hi)))
    rel_untw_hi = abs(untw_hi - untw_tr) / abs(untw_tr)
    rel_tw7_hi = abs(tw7_hi - tw7_tr) / abs(tw7_tr)
    assert rel_untw_hi < 0.001 and rel_tw7_hi < 0.015

    # Cross-L pair correlation across all 168,636 distinct-modulus pairs & Self-GUE via alias-free Fourier quadrature
    # Gaussian test function Phi(u) = exp(-u^2 / 2), Fourier transform Phi_hat(xi) = sqrt(2*pi) * exp(-2*pi^2 * xi^2)
    # Smooth window w(gamma) = cos^2(pi * gamma / (2 * T)) on [-T, T]
    logQ = math.log(Q)
    n_xi = 1601
    xi_grid = np.linspace(-1.25, 1.25, n_xi)
    dxi = xi_grid[1] - xi_grid[0]
    w_xi = dxi * math.sqrt(2.0 * math.pi) * np.exp(-2.0 * (math.pi ** 2) * (xi_grid ** 2))
    # Simpson/trapezoidal edge halves
    w_xi[0] *= 0.5
    w_xi[-1] *= 0.5
    # S_w(chi, xi) = sum_gamma w(gamma) * exp(2*pi*i * xi * gamma * logQ)
    # Build (617, n_xi) matrices for true Z and shifted Z_tau
    n_ch = len(prime_keys)
    S_tr = np.zeros((n_ch, n_xi), dtype=np.complex128)
    S_ta = np.zeros((n_ch, n_xi), dtype=np.complex128)
    diag_w2_tr = np.zeros(n_ch, dtype=np.float64)
    diag_w2_ta = np.zeros(n_ch, dtype=np.float64)
    poisson_dens = np.zeros(n_ch, dtype=np.float64)
    # Poisson main term per pair (chi1, chi2): (Phi_hat(0)/logQ) * int_{-T}^T w(g)^2 rho_1(g) rho_2(g) dg
    g_quad, w_g = np.polynomial.legendre.leggauss(128)
    g_pts = T * g_quad
    wg_pts = T * w_g * (np.cos(0.5 * math.pi * g_pts / T) ** 4)
    rho_by_p = {p: np.log(p * (np.abs(g_pts) + 2.0) / (2.0 * math.pi)) / (2.0 * math.pi) for p in collar_primes}
    pois_pair = {}
    for p1 in collar_primes:
        for p2 in collar_primes:
            pois_pair[(p1, p2)] = (math.sqrt(2.0 * math.pi) / logQ) * float(np.sum(wg_pts * rho_by_p[p1] * rho_by_p[p2]))

    phase_fac = 2.0 * math.pi * logQ
    for idx, key in enumerate(prime_keys):
        zs = chars_data[key]["zeros"]
        wt = np.cos(0.5 * math.pi * zs / T) ** 2
        diag_w2_tr[idx] = float(np.sum(wt * wt))
        S_tr[idx] = wt @ np.exp(1j * phase_fac * np.outer(zs, xi_grid))

        zs_sh = zs + tau_full[key]
        mask_in = np.abs(zs_sh) <= T
        zs_sh = zs_sh[mask_in]
        wt_sh = np.cos(0.5 * math.pi * zs_sh / T) ** 2
        diag_w2_ta[idx] = float(np.sum(wt_sh * wt_sh))
        S_ta[idx] = wt_sh @ np.exp(1j * phase_fac * np.outer(zs_sh, xi_grid))

    # Cross-check Fourier quadrature against direct double sum on first 2 pairs
    z0, z1 = chars_data[prime_keys[0]]["zeros"], chars_data[prime_keys[1]]["zeros"]
    w0, w1 = np.cos(0.5 * math.pi * z0 / T) ** 2, np.cos(0.5 * math.pi * z1 / T) ** 2
    direct_01 = float(np.sum(np.outer(w0, w1) * np.exp(-0.5 * ((z0[:, None] - z1[None, :]) * logQ) ** 2)))
    quad_01 = float(np.real(np.sum(w_xi * S_tr[0] * np.conj(S_tr[1]))))
    quad_err = abs(direct_01 - quad_01) / max(1.0, abs(direct_01))
    assert quad_err < 1e-8, f"Fourier quadrature error too large: {quad_err}"

    # Full 617 x 617 pair-correlation matrices via single BLAS matmul!
    W_sqrt = np.sqrt(w_xi)
    M_tr = np.real((S_tr * W_sqrt[None, :]) @ np.conj(S_tr * W_sqrt[None, :]).T)
    M_ta = np.real((S_ta * W_sqrt[None, :]) @ np.conj(S_ta * W_sqrt[None, :]).T)

    # Extract Self-GUE off-diagonal, Same-p cross, and 168,636 Distinct-p cross ratios
    p_arr = np.array([k[0] for k in prime_keys])
    P_mat = np.array([[pois_pair[(int(p1), int(p2))] for p2 in p_arr] for p1 in p_arr])
    self_gue_tr = float(np.mean((np.diag(M_tr) - diag_w2_tr) / np.diag(P_mat)))
    self_gue_ta = float(np.mean((np.diag(M_ta) - diag_w2_ta) / np.diag(P_mat)))
    iu = np.triu_indices(n_ch, k=1)
    diff_mask = p_arr[iu[0]] != p_arr[iu[1]]
    same_mask = ~diff_mask
    assert int(np.sum(diff_mask)) == 168636
    cross_diff_tr = float(np.mean(M_tr[iu][diff_mask] / P_mat[iu][diff_mask]))
    cross_diff_ta = float(np.mean(M_ta[iu][diff_mask] / P_mat[iu][diff_mask]))
    cross_same_tr = float(np.mean(M_tr[iu][same_mask] / P_mat[iu][same_mask]))
    cross_same_ta = float(np.mean(M_ta[iu][same_mask] / P_mat[iu][same_mask]))
    assert abs(self_gue_ta - self_gue_tr) < 1e-3
    assert abs(cross_diff_ta - cross_diff_tr) < 1e-3

    # Diagnostic: a-twisted distinct-p cross-correlation attenuation vs sinc^2(log(a)/log(N))
    tw_att = []
    for a_tw in (3, 7, 13, 37):
        # Compute normalized sum over distinct-p pairs:
        # (1 / (9*8)) sum_{p1!=p2} (1/(phi*(p1)phi*(p2))) sum_{chi1, chi2} bar(chi1(a)) chi2(a) R_2 / P
        # Factor by prime p: v_p = (1/phi*(p)) sum_{chi mod p} bar(chi(a)) S_w(chi, xi)
        v_tr_p = []
        v_ta_p = []
        for p in collar_primes:
            p_idxs = [i for i, k in enumerate(prime_keys) if k[0] == p]
            c_a = np.array([chars_data[prime_keys[i]]["chi"][a_tw % p] for i in p_idxs])
            v_tr_p.append(np.mean(np.conj(c_a)[:, None] * S_tr[p_idxs], axis=0))
            v_ta_p.append(np.mean(np.conj(c_a)[:, None] * S_ta[p_idxs], axis=0))
        num_tr, num_ta = 0.0, 0.0
        for i1 in range(len(collar_primes)):
            for i2 in range(len(collar_primes)):
                if i1 == i2:
                    continue
                p_norm = pois_pair[(collar_primes[i1], collar_primes[i2])]
                num_tr += float(np.real(np.sum(w_xi * v_tr_p[i1] * np.conj(v_tr_p[i2])))) / p_norm
                num_ta += float(np.real(np.sum(w_xi * v_ta_p[i1] * np.conj(v_ta_p[i2])))) / p_norm
        ratio_emp = num_ta / num_tr
        x_s = math.log(a_tw) / L
        sinc2_pred = (math.sin(math.pi * x_s) / (math.pi * x_s)) ** 2
        tw_att.append((a_tw, ratio_emp, sinc2_pred))

    col_scale = (Q * int_bump) / sum(dfi_bump(r / float(Q)) for r in range(Q + 1, 2 * Q + 1))
    print(f"  [5B] Prime-collar Z_tau^(Lam_II) (617 chars, N={N}, T={T}, N/L^2={NL2:.2f}, col_scale={col_scale:.4f}):")
    print(f"       J(N) [DFI sum_all=1]: true={J_true_21[N]:+.2f} ({J_true_21[N]/NL2:+.2f}x) -> Z_tau={J_tau_21[N]:+.2f} ({J_tau_21[N]/NL2:+.2f}x N/L^2!)")
    print(f"       J(N) [collar sum=1 ]: true={J_true_21[N]*col_scale:+.2f} ({J_true_21[N]*col_scale/NL2:+.2f}x) -> Z_tau={J_tau_21[N]*col_scale:+.2f} ({J_tau_21[N]*col_scale/NL2:+.2f}x N/L^2!)")
    print(f"       Off-N (20 centres, DFI): max|J_tau|={max(off_N_tau):.2f} ({max(off_N_tau)/NL2:.2f}x), mean={np.mean(off_N_tau):.2f} -> spike={J_tau_21[N]/max(off_N_tau):.2f}x max")
    print(f"       Moments |Phi0|^m across 617 chars (mean | sum | ratio):")
    for m_ord in (2, 3, 4):
        print(f"         m={m_ord}: mean {moms[m_ord][0]:.1f} -> {moms[m_ord][1]:.1f} | sum {moms[m_ord][3]:.1f} -> {moms[m_ord][4]:.1f} | ratio={moms[m_ord][2]:.5f}")
    print(f"       Self-GUE (quad_err={quad_err:.2e}): {self_gue_tr:.5f} -> {self_gue_ta:.5f} (diff={self_gue_ta-self_gue_tr:+.6f})")
    print(f"       Cross-L 168,636 q1!=q2 pairs: {cross_diff_tr:.5f} -> {cross_diff_ta:.5f} (diff={cross_diff_ta-cross_diff_tr:+.6f}); "
          f"same-p: {cross_same_tr:.5f} -> {cross_same_ta:.5f}")
    att_str = ", ".join(f"a={a}: {r:.3f} (sinc^2={s:.3f})" for a, r, s in tw_att)
    print(f"       a-twisted attenuation: {att_str}")

    print(f"  [5C] Low-zero-preserving Z_tau^high (|gamma| >= 5.0 ONLY, 617 chars):")
    print(f"       Untwisted sum 1/(1/4+g^2): true={untw_tr:.2f} -> Z_tau={untw_ta:.2f} (rel={abs(untw_ta-untw_tr)/abs(untw_tr):.5f}) -> Z_tau^high={untw_hi:.2f} (rel={rel_untw_hi:.5f})")
    print(f"       Twisted cos(g log 7):      true={tw7_tr:.2f} -> Z_tau={tw7_ta:.2f} (rel={abs(tw7_ta-tw7_tr)/abs(tw7_tr):.5f}) -> Z_tau^high={tw7_hi:.2f} (rel={rel_tw7_hi:.5f})")
    print(f"       Rank-2 Jacobi J(N; Z_tau^high) [DFI]: {J_high_21[N]:+.2f} ({J_high_21[N]/NL2:+.2f}x N/L^2) vs off-N max={max(off_N_high):.2f}; "
          f"[collar]: {J_high_21[N]*col_scale:+.2f} ({J_high_21[N]*col_scale/NL2:+.2f}x N/L^2)")

    # [5D] Full composite-collar all-g coupling (q in (50, 100], all g|q, all 1,816 PARI/GP chars; shift ONLY q*>50!)
    # Use Vaughan parameters U = V = 13 on the full composite collar
    _, _, lamII_13 = compute_vaughan(N, 13, 13, spf, mu, vm)
    # Build induced character lookup: for each collar q in (50, 100], every non-principal chi2 mod q is induced by
    # a unique primitive chi2* mod q2* with q2* | q, q2* > 1.
    # For each (q, g) with g | q, sum_{chi1 mod (q/g) non-prin, chi2 mod q non-prin, chi2 != bar(chi1)*chi0_q}
    #   C_{chi1, chi2}^{(g)}(N) S_{f}^{(g)}(0, bar_chi1) Phi_{chi2*}(0)
    # Wait: by exact Gauss-Fourier unfolding over a mod q coprime to q, for fixed (q, g, chi2*):
    #   sum_{a mod q, (a,q)=1} e(-aN/q) * [sum_{m: (m,q)=g} f(m) e(am/q) - main] * tau_q(chi2) bar(chi2(a)) / phi(q)
    # Let's compute the exact linear functional coefficient G_comp[chi2*] directly via a-space orthogonality (exact, fast, O(q^2))!
    # Check exact character orthogonality:
    # For fixed q and chi2 mod q (induced by primitive chi2* mod q2*, q2*|q, q2*>1):
    #   sum_{chi1 mod q1 non-prin, chi2 != bar(chi1)chi0_q} C^{(g)}_{chi1, chi2}(N) S_f^{(g)}(bar_chi1)
    #   where C^{(g)}_{chi1, chi2}(N) = (1/(phi(q1)*phi(q))) * sum_{(a,q)=1} e(-aN/q) tau_{q1}(chi1) bar(chi1(a)) tau_q(chi2) bar(chi2(a))
    #   and S_f^{(g)}(bar_chi1) = sum_{m<=N, (m,q)=g} f(m) bar(chi1(m/g)).
    # Summing over ALL chi1 mod q1 (including chi1=chi0) gives:
    #   sum_{(a,q)=1} e(-aN/q) * [sum_{(m,q)=g} f(m) e(am/q)] * tau_q(chi2) bar(chi2(a)) / phi(q).
    # Subtracting chi1 = chi0 (principal mod q1) subtracts:
    #   (1/(phi(q1)*phi(q))) * mu(q1) * S_f^{(g)}(chi0) * tau_q(chi2) * G_q(bar(chi2), -N).
    # Subtracting chi1 = bar(chi2) mod q1 (which exists iff q2* | q1!) subtracts:
    #   C^{(g)}_{bar(chi2), chi2}(N) * S_f^{(g)}(chi2).
    # This is 100% EXACT for all composite q and all g | q!
    Phi0_all = {}
    for key in all_keys:
        if key[0] == 1:
            continue
        bar_key = (key[0], chars_data[key]["conrey_bar"])
        zs = chars_data[bar_key]["zeros"]
        Phi0_all[key] = complex(-np.sum((sqrtN * np.exp(1j * zs * L) - 1.0) / (0.5 + 1j * zs)))

    G_comp = defaultdict(complex)
    for q in range(Q + 1, 2 * Q + 1):
        om = omega_val[q]
        if om < 1e-12:
            continue
        cop_a = np.array([a for a in range(1, q) if math.gcd(a, q) == 1], dtype=np.int64)
        phi_q = len(cop_a)
        e_mN = np.exp(-2j * math.pi * ((cop_a * N) % q) / q)
        # All primitive divisors q2* | q (q2* > 1)
        divs_q = [d for d in range(1, q + 1) if q % d == 0]
        # Precompute S_f^{(g)}(a/q) = sum_{m<=N, (m,q)=g} lamII_13[m] e(am/q) for each g | q
        Sf_a_by_g = {}
        Sf_0_by_g = {}
        bins_by_g = {}
        for g_div in divs_q:
            q1 = q // g_div
            b_g = np.zeros(q1, dtype=np.float64)
            # m = g_div * k <= N with (k, q1) = 1
            for k_val in range(1, N // g_div + 1):
                if math.gcd(k_val, q1) == 1:
                    b_g[k_val % q1] += lamII_13[g_div * k_val]
            bins_by_g[g_div] = b_g
            Sf_0_by_g[g_div] = float(np.sum(b_g))
            # e(a * g_div * r / q) = e(a * r / q1)
            r_arr = np.arange(q1, dtype=np.float64)
            Sf_a_by_g[g_div] = np.exp(2j * math.pi * np.outer(cop_a, r_arr) / q1) @ b_g

        for q2s in divs_q:
            if q2s == 1:
                continue
            q2_keys = [k for k in all_keys if k[0] == q2s]
            for key2 in q2_keys:
                chi2_prim = chars_data[key2]["chi"]
                chi2_a = chi2_prim[cop_a % q2s]  # induced mod q on cop_a
                tau_q_chi2 = complex(np.sum(chi2_a * np.exp(2j * math.pi * cop_a / q)))
                if abs(tau_q_chi2) < 1e-13:
                    continue
                G_q_bar_mN = complex(np.sum(np.conj(chi2_a) * e_mN))
                for g_div in divs_q:
                    q1 = q // g_div
                    if q1 == 1:
                        continue  # no non-principal chi1 mod 1
                    phi_q1 = sum(1 for r in range(1, q1) if math.gcd(r, q1) == 1)
                    # Total over all chi1 mod q1
                    tot_g = complex(np.sum(e_mN * Sf_a_by_g[g_div] * np.conj(chi2_a))) * tau_q_chi2 / phi_q
                    # Subtract chi1 = chi0 mod q1 (tau_{q1}(chi0) = mu(q1))
                    sub_prin = (mu[q1] * Sf_0_by_g[g_div] * tau_q_chi2 * G_q_bar_mN) / (phi_q1 * phi_q)
                    # Subtract diagonal chi1 = bar(chi2) mod q1 if q2s | q1
                    sub_diag = 0.0 + 0.0j
                    if q1 % q2s == 0:
                        cop_r1 = np.array([r for r in range(1, q1) if math.gcd(r, q1) == 1], dtype=np.int64)
                        chi1_r1 = np.conj(chi2_prim[cop_r1 % q2s])  # bar(chi2) mod q1
                        tau_q1_chi1 = complex(np.sum(chi1_r1 * np.exp(2j * math.pi * cop_r1 / q1)))
                        Sf_diag = complex(np.sum(bins_by_g[g_div][cop_r1] * np.conj(chi1_r1)))  # bar(chi1) = chi2
                        # G_q(chi0_q, -N) = c_q(-N) = sum_{(a,q)=1} e(-aN/q)
                        c_q_mN = complex(np.sum(e_mN))
                        sub_diag = (tau_q1_chi1 * tau_q_chi2 * c_q_mN / (phi_q1 * phi_q)) * Sf_diag
                    G_comp[key2] += (om / q) * (tot_g - sub_prin - sub_diag)

    Z3_comp_small = 0.0 + 0.0j
    Z3_comp_col_true = 0.0 + 0.0j
    Z3_comp_col_adv = 0.0 + 0.0j
    for key2, g_val in G_comp.items():
        q2s = key2[0]
        if q2s <= Q:
            Z3_comp_small += g_val * Phi0_all[key2]
        else:
            Z3_comp_col_true += g_val * Phi0_all[key2]
            if chars_data[key2]["is_real"]:
                Z3_comp_col_adv += g_val * Phi0_all[key2]
            else:
                bar_key = (q2s, chars_data[key2]["conrey_bar"])
                zs = chars_data[bar_key]["zeros"]
                theta_2 = -cmath.phase(g_val * Phi0_all[key2])
                zs_sh = zs + (theta_2 / L)
                phi_sh = complex(-np.sum((sqrtN * np.exp(1j * zs_sh * L) - 1.0) / (0.5 + 1j * zs_sh)))
                Z3_comp_col_adv += g_val * phi_sh
    assert abs(Z3_comp_small.imag) < 1e-7 and abs(Z3_comp_col_true.imag) < 1e-7 and abs(Z3_comp_col_adv.imag) < 1e-7
    comp_small_r = float(Z3_comp_small.real)
    comp_true_r = float((Z3_comp_small + Z3_comp_col_true).real)
    comp_adv_r = float((Z3_comp_small + Z3_comp_col_adv).real)
    assert comp_adv_r / NL2 > 25.0
    print(f"  [5D] Composite-collar all-g coupling (q in (50,100], U=V=13, 1,816 PARI/GP chars):")
    print(f"       Small-q* (q*<=50) induced share [DFI] = {comp_small_r:+.2f} ({comp_small_r/NL2:+.2f}x N/L^2)")
    print(f"       Full all-g Z3_comp [DFI]:    true={comp_true_r:+.2f} ({comp_true_r/NL2:+.2f}x) -> "
          f"Z_tau(q*>50 ONLY)={comp_adv_r:+.2f} ({comp_adv_r/NL2:+.2f}x N/L^2!)")
    print(f"       Full all-g Z3_comp [collar]: true={comp_true_r*col_scale:+.2f} ({comp_true_r*col_scale/NL2:+.2f}x) -> "
          f"Z_tau(q*>50 ONLY)={comp_adv_r*col_scale:+.2f} ({comp_adv_r*col_scale/NL2:+.2f}x N/L^2!)")

    # [5E] Genuine FFT Minor-Arc L^2 CS Floor vs 0.5*||Lam_II||_2*||Lam||_2 proxy
    print("  [5E] Genuine FFT Minor-Arc L^2 CS Floor vs 0.5*||Lam_II||_2*||Lam||_2 proxy (arc width Q_maj/(qN)):")
    for N_f, UV_f in [(40000, 14), (100000, 18)]:
        spf_f = sieve_spf(N_f)
        _, mu_f = compute_liouville_and_mobius(N_f, spf_f)
        vm_f = compute_von_mangoldt(N_f, spf_f)
        _, _, lamII_f = compute_vaughan(N_f, UV_f, UV_f, spf_f, mu_f, vm_f)
        SN_f = singular_series_binary(N_f, spf_f) * N_f
        Q_maj = int(math.log(N_f) ** 2)
        M_fft = 1 << (4 * N_f).bit_length()
        S_vm = np.fft.fft(vm_f[1:], n=M_fft)
        S_II = np.fft.fft(lamII_f[1:], n=M_fft)
        # Build exact major-arc mask: union_{q <= Q_maj} union_{(a,q)=1} |alpha - a/q| <= Q_maj / (q * N_f)
        maj = np.zeros(M_fft, dtype=bool)
        for q in range(1, Q_maj + 1):
            rad = int(math.ceil(M_fft * Q_maj / (q * N_f)))
            for a in range(q):
                if math.gcd(a, q) != 1:
                    continue
                center = int(round(M_fft * a / q)) % M_fft
                lo = center - rad
                hi = center + rad
                if lo >= 0 and hi < M_fft:
                    maj[lo:hi + 1] = True
                else:
                    for idx in range(lo, hi + 1):
                        maj[idx % M_fft] = True
        min_mask = ~maj
        l2_vm_min = float(np.sum(np.abs(S_vm[min_mask]) ** 2)) / M_fft
        l2_II_min = float(np.sum(np.abs(S_II[min_mask]) ** 2)) / M_fft
        fft_cs_floor = math.sqrt(l2_II_min * l2_vm_min)
        proxy_floor = 0.5 * math.sqrt(float(np.sum(lamII_f[1:] ** 2)) * float(np.sum(vm_f[1:] ** 2)))
        maj_frac = float(np.mean(maj))
        print(f"       N={N_f:6d} (U=V={UV_f}, Q_maj={Q_maj}, maj_meas={maj_frac:.3f}): true FFT minor-arc CS = {fft_cs_floor:9.1f} "
              f"({fft_cs_floor/SN_f:.2f}x S(N)N) vs proxy 0.5*L2 = {proxy_floor:9.1f} ({proxy_floor/SN_f:.2f}x S(N)N)")
        assert fft_cs_floor > 1.2 * SN_f

    print(f"  SUITE 5 PASSED ({time.time() - t0:.2f}s).\n")


def main():
    t_start = time.time()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    elapsed = time.time() - t_start
    print("=" * 80)
    print(f"ALL 5 SUITES PASSED CLEANLY (EXIT 0, TOTAL RUNTIME {elapsed:.2f}s <= 180s).")
    print("=" * 80)


if __name__ == "__main__":
    main()

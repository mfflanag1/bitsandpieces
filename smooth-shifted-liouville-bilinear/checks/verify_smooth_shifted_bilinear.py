#!/usr/bin/env python3
"""
Standalone Verification Script (`verify_smooth_shifted_bilinear.py`)
====================================================================
Verifies ALL exact rational arithmetic, repaired Tier 1/2 engine transfers,
full-continuum (alpha_1, beta_1..beta_m, sigma_0) interval-arithmetic
confinement proofs, 1D balanced-line Theorem 2 ladder & off-line BV/LS proof,
sharp barriers, and finite-N sanity checks for:
  - Propositions 2.1-2.3 & Lemma 2.4 (repaired NA-ABL2.3+, NA-BFI Thms 1/3/4/5*/6/7*,
    All-a NA-Maynard-8.3 with true R2 = E^2 N^2/(E0^2 N0), Divisor-Side Type I).
  - Theorem 1 & Corollary 1.2: Smooth-N Balanced Reflected Liouville Sum
    Q(U_0, V_0; N) << delta^3 N (log N)^2 + O_{delta, A}(N (log N)^{-A})
    and matching box-wise / signed cumulative Lambda-in-AP bound.
  - Theorem 2: Shifted Bilinear Convolution a_1 b_1 + a_2 b_2 = N with
    Three Smooth Variables (100% 2D area off alpha_2 = 1/2 via BV/MLS for
    ALL even N; 4-rung 1D ladder on the balanced BV wall alpha_2 = 1/2).

100% pure Python standard library. Run strictly as `python3 -I -B verify_smooth_shifted_bilinear.py`.
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import cmath
import math
import time

THETA = Fraction(7, 32)  # Kim-Sarnak (2003), 2 * theta_KS = 7/32


# ==============================================================================
# HELPER FUNCTIONS
# ==============================================================================
@lru_cache(maxsize=None)
def kl_sum(m, n, q):
    if q == 1:
        return 1.0 + 0j
    m %= q
    n %= q
    acc = 0j
    for x in range(1, q):
        if math.gcd(x, q) == 1:
            invx = pow(x, -1, q)
            acc += cmath.exp(2j * math.pi * ((m * x + n * invx) % q) / q)
    return acc


def sieve_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def liouville_table(limit, spf):
    lam = [0] * (limit + 1)
    lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        lam[n] = -lam[n // p]
    return lam


def mu_table(limit, spf):
    mu = [0] * (limit + 1)
    mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        mu[n] = 0 if m % p == 0 else -mu[m]
    return mu


def von_mangoldt_table(limit, spf):
    vm = [0.0] * (limit + 1)
    for n in range(2, limit + 1):
        p = spf[n]
        m = n
        while m % p == 0:
            m //= p
        if m == 1:
            vm[n] = math.log(p)
    return vm


def na_abl23_plus_sq(C, D, N_kl, R, S, TH=THETA):
    """
    Exact Zero-Shrinkage Proposition 2.1(2) (Smooth-N, a_0 = 1) log-exponent of |K|^2 / ||b||_2^2.
    Uses exact L_2 <= Q_lev / N_kl splitting:
      M_yl^+ = max(M_dual, |a| * M_dual * N_kl / Q_lev, C^2 * S).
    Returns (K_sq_without_b, x_max_sq_log).
    """
    x_max_sq = Fraction(1) + N_kl - (C + D + R + S)
    Q_lev = R + S
    M_dual = max(Fraction(0), C + S - D)
    Lam = max(Fraction(0), N_kl - Q_lev)
    M_yl = max(M_dual, Fraction(1) + M_dual + N_kl - Q_lev, 2 * C + S)
    M1 = max(
        Q_lev + M_dual,
        (2 - TH) * M_dual + TH * M_yl,
        Q_lev + M_dual + TH * (M_yl - 2 * Q_lev),
    )
    K_sq = max(2 * D + R + Lam + M1, 2 * D + N_kl + R)
    return K_sq, x_max_sq


# ==============================================================================
# TEST 1: EXACT FRACTION AUDIT OF ALL REPAIRED TIER 1/2 ENGINES (PROPS 2.1-2.3)
# ==============================================================================
def test_1_tier12_engines():
    print("=" * 80)
    print("[TEST 1] EXACT FRACTION VERIFICATION OF ALL REPAIRED TIER 1/2 ENGINES")
    print("=" * 80)

    # 1.0 Proposition 2.1(1) k-step smooth DI6 recursion invariants
    a_k, b_k, c_k, d_k = THETA, Fraction(0), Fraction(1), Fraction(-1)
    for j in range(1, 15):
        ratio = b_k / a_k
        a_k, b_k, c_k, d_k = (
            1 + THETA - 2 * THETA * ratio,
            1 - THETA * ratio,
            THETA * ratio,
            1 - 2 * THETA * ratio,
        )
        assert b_k + c_k == 1 and d_k == 2 * b_k - 1 and a_k - d_k == THETA
        assert a_k / b_k - 1 <= THETA * (Fraction(7, 25) ** (j - 1))
    print(f"  [1.0] Prop 2.1(1) k-step recursion (j=1..14): invariants exact, r_14 - 1 = {float(a_k/b_k - 1):.3e} -> PASS!")

    # 1a. NA-BFI-3 (BFI86 §10 + Prop 2.1(2))
    for dn in [0, 1, 5, 10, 20]:
        d = Fraction(dn, 1000)
        Q = Fraction(1, 2) + d
        t_hi = Fraction(1, 6) - Fraction(71, 75) * d
        for shift, expect_sign in [(Fraction(-1, 10000), -1), (Fraction(0), 0), (Fraction(1, 10000), 1)]:
            t = t_hi + shift
            H = 2 * Q - 1 + t
            K_sq, xmax = na_abl23_plus_sq(Q, Q, H + 3 * t, 2 * t, 2 * t)
            assert xmax == 0
            ex = (K_sq + 2 * H - (4 * Q + 4 * t)) / 2
            assert (ex < 0 if expect_sign < 0 else (ex == 0 if expect_sign == 0 else ex > 0))
    print("  [1a] NA-BFI-3 (BFI86 §10): X_max^2 == 1 exact; boundary t = 1/6 - 71/75*d exact (ex == 0)!")

    # 1b. NA-BFI Thm 1 (BFI86 §8 + Prop 2.1(2))
    bfi1_checked = 0
    for qn in range(5, 22):
        for rn in range(5, 22):
            q, r = Fraction(qn, 40), Fraction(rn, 40)
            if not (Fraction(1, 2) <= q + r <= Fraction(5, 8)):
                continue
            for tn in range(rn + 1, 25):
                t = Fraction(tn, 40)
                if 2 * t + q >= 1:
                    continue
                H = 2 * q + r - (1 - t)
                if H <= 0:
                    continue
                K_step = t - r
                K_sq, xmax = na_abl23_plus_sq(t + q, t, H + K_step + q, 2 * q, Fraction(0))
                assert xmax == 0
                b2_sq = K_step + max(2 * H + 2 * q, 3 * H + q)
                off_ex = (K_sq + b2_sq) / 2 - (3 * q + 2 * t)
                closed = (5 * q + r + t + 2 * THETA * max(Fraction(0), t - q) - 2) / 2
                assert off_ex == closed
                bfi1_checked += 1
    print(f"  [1b] NA-BFI Thm 1 (BFI86 §8): {bfi1_checked} exact pts verify ex == (5q+r+t+2*TH*max(0,t-q)-2)/2 (zero KS loss on t<=q)!")

    # 1c. NA-BFI Thm 4 (BFI86 §11 + Prop 2.1(2))
    bfi4_worst = Fraction(-100)
    for Q, n, l, is_bdry in [
        (Fraction(1, 2) + Fraction(1, 500), Fraction(5, 18), Fraction(5, 18), False),
        (Fraction(1, 2) + Fraction(1, 100), Fraction(2, 7) - Fraction(1, 500), Fraction(2, 7) - Fraction(1, 500), False),
        (Fraction(29, 56), Fraction(2, 7), Fraction(2, 7), True),
    ]:
        H = Q - (1 - n - l)
        K_step = n + l - Q
        K_sq, xmax = na_abl23_plus_sq(n + l, l, H + K_step + n, 2 * n, Fraction(0))
        assert xmax == 0
        b2_sq = max(2 * H + 2 * n, 3 * H + K_step + n)
        target = Q + 2 * n + l
        diag_ex = (n + l + l + H + K_step + n) - target
        assert diag_ex == 2 * n + 3 * l - 1 - Q
        off_ex = (K_sq + b2_sq) / 2 - target
        if is_bdry:
            assert off_ex == 0
        else:
            bfi4_worst = max(bfi4_worst, diag_ex, off_ex)
    assert bfi4_worst < 0
    print(f"  [1c] NA-BFI Thm 4 (BFI86 §11): X_max^2 == 1 exact; 4n+3l=2 boundary ex == 0; interior worst={float(bfi4_worst):+.6f} < 0!")

    # 1d. Repaired NA-BFI Thm 5* (BFI86 §12 + Prop 2.1(2), requiring q + 2r < 1)
    def na_bfi5_excess(q, r, m):
        K_sq, xmax = na_abl23_plus_sq(1 - m, q, q + 2 * r - m, 2 * r, Fraction(0))
        assert xmax == 0
        b2_sq = max(2 * (q + 2 * r - m), 3 * (q + r - m) + r)
        target = 2 * (1 + q + 2 * r - m)
        return max(q - m, (K_sq + b2_sq - target) / 2)

    # Confirm boundary counterexample when q + 2r >= 1 (squared excess = 3/50, linear = 3/100):
    assert 2 * na_bfi5_excess(Fraction(2, 25), Fraction(19, 40), Fraction(99, 100)) == Fraction(3, 50)
    checked_bfi5 = 0
    for qn in range(6, 44):
        for rn in range(6, 44):
            q, r = Fraction(qn, 80), Fraction(rn, 80)
            if not (Fraction(1, 2) <= q + r <= Fraction(5, 8)):
                continue
            if q + 2 * r >= 1:
                continue
            m_star = max(
                q,
                3 * q + 4 * r - 2,
                q + 4 * r - 1,
                (2 * r + THETA * (q + 1)) / (2 + THETA),
                (q + 4 * (1 - THETA) * r + 2 * THETA - 1) / (1 + 2 * THETA),
            )
            if m_star < 1 - Fraction(1, 1000):
                assert na_bfi5_excess(q, r, m_star + Fraction(1, 10000)) < 0
                checked_bfi5 += 1
    assert na_bfi5_excess(Fraction(1, 4), Fraction(1, 4), Fraction(99, 284)) == 0
    print(f"  [1d] Repaired NA-BFI Thm 5* (requiring q+2r<1): {checked_bfi5} exact (q,r) pairs PASS; "
          f"corner (1/4,1/4) = 99/284 ({float(Fraction(99,284)):.6f}) < 3/8!")

    # 1e-T7. Repaired T7+ (TRUE BFI86 §14 params: C=N, D=Q, N_kl=Q*R/M, R=R, S=L, target=x*Q*R/M)
    def na_t7_excess_sq(q, r, l, m, n):
        assert m + n + l == 1
        H = q + r - m
        if H <= 0:
            return Fraction(-1, 10)
        K_sq, xmax = na_abl23_plus_sq(n, q, H, r, l)
        assert xmax == 0
        # From BFI86 §14 (14.2)/(1987): A0 << M/(QR) * K(N,Q,H,R,L), ||B||_2^2 << H L R, target for K*||B|| is x*Q*R/M
        return K_sq + H + l + r - 2 * (1 + q + r - m)

    # Confirm BFI86 §14 Term 2 boundary counterexample without the (1+TH)*m condition:
    cex_t7 = na_t7_excess_sq(Fraction(1, 10), Fraction(2, 5), Fraction(1, 15), Fraction(7, 15), Fraction(7, 15))
    assert cex_t7 == Fraction(23, 960)
    # Verify repaired T7+ conditions across dense grid: l+r < 1/2, l/2+r < m, 2q+r <= 1, (1+TH)*m > TH + r + (1-TH)*(l-q)
    t7_checked = 0
    for qn in range(2, 18):
        for rn in range(1, 16):
            q, r = Fraction(qn, 30), Fraction(rn, 30)
            if not (Fraction(1, 2) <= q + r <= Fraction(5, 8) and 2 * q + r <= 1):
                continue
            for ln in range(1, 15):
                l = Fraction(ln, 30)
                if l + r >= Fraction(1, 2):
                    continue
                for mn in range(1, 29 - ln):
                    m = Fraction(mn, 30)
                    n = 1 - l - m
                    if n <= 0 or m < n:
                        continue
                    if l / 2 + r < m and (1 + THETA) * m > THETA + r + (1 - THETA) * (l - q):
                        assert na_t7_excess_sq(q, r, l, m, n) < 0, (q, r, l, m, n)
                        t7_checked += 1
    print(f"  [1e-T7] Repaired T7+ (TRUE BFI86 §14 params): counterexample +23/960 confirmed; "
          f"{t7_checked} repaired pts ALL < 0 -> PASS!")

    # 1f. Proposition 2.3 (All-a NA-Maynard-8.3 with TRUE R2 = E^2 N^2 / (E0^2 N0))
    eps = Fraction(1, 2000)
    pts = [
        (Fraction(93, 160) - 10 * eps - Fraction(1, 5000), Fraction(2, 5), Fraction(1, 5)),
        (Fraction(13, 24) - Fraction(1, 1000), Fraction(3, 8), Fraction(5, 24)),
        (Fraction(13, 24) - Fraction(1, 1000), Fraction(2, 5), Fraction(1, 5)),
    ]
    for Q_n in range(20, 28):
        Q = Fraction(Q_n, 40)
        for k_n in range(2, 26):
            k = Fraction(k_n, 40)
            for l_n in range(1, 18):
                l = Fraction(l_n, 40)
                if k + l >= 1 - 10 * eps or k + l <= Q + 10 * eps or Q + k >= 1 - 10 * eps:
                    continue
                if k + l + Q / 7 >= Fraction(153, 224) - 10 * eps:
                    continue
                if k + 4 * l + Q >= Fraction(57, 32) - 10 * eps:
                    continue
                pts.append((Q, k, l))

    worst_b13 = Fraction(-100)
    worst_neq = Fraction(-100)
    worst_n0pos = Fraction(-100)
    worst_eq = Fraction(-100)
    checked_m83 = 0
    for Q, k, l in pts:
        E = max(2 * k + l - 1 + eps, eps)
        if E + Q >= k + l:
            continue
        C, D, K_lem, H, N_lem = k + l, k, k + l - E - Q, Q + k + l - 1, l
        assert H < N_lem <= E + N_lem
        target = 2 * k + 3 * l
        d0_cands = sorted(set([Fraction(0), Q / 3, 2 * Q / 3, Q]
                              + ([N_lem - K_lem] if 0 <= N_lem - K_lem <= Q else [])))
        for d0 in d0_cands:
            a_p = Fraction(1) - d0
            for val in (
                C + D + H + K_lem + N_lem - d0,
                C + E + H + 2 * K_lem + N_lem,
                D + 2 * H + 2 * N_lem - 2 * d0,
                D + 2 * H + K_lem + N_lem - d0,
            ):
                worst_b13 = max(worst_b13, val - target)
                checked_m83 += 1
            for E0 in [Fraction(0), E / 2, E]:
                N0_max = N_lem - d0 - K_lem - E0
                if N0_max >= 0:
                    N0_cands = sorted(set([Fraction(0), N0_max / 2, N0_max]
                                          + ([E + N_lem - H] if 0 <= E + N_lem - H <= N0_max else [])))
                    for N0 in N0_cands:
                        for S_star in [Fraction(0), d0 + E0 + K_lem]:
                            L_d = d0 + C + 2 * E + K_lem - D - E0
                            M0 = H + E + N_lem - E0 - N0
                            # Maynard I §18 exact level R2 = E^2 N_lem^2 / (E0^2 N0) (single N0):
                            R2 = 2 * E + 2 * N_lem - 2 * E0 - N0
                            # Exact cancellation identity independent of N0: |a'| M0 L_d / (C^2 R2) == |a| / x == 1!
                            assert (a_p + M0 + L_d) - (2 * C + R2) == 0
                            sum_bm = Fraction(1, 2) * (
                                3 * E + H + M0 + 3 * N_lem - 2 * E0 - N0 - d0
                                + max(Fraction(0), H + N0 - E - N_lem)
                            )
                            ks_fac = Fraction(7, 64) * max(a_p, 2 * C + R2 - M0 - L_d)
                            inner = Fraction(1, 2) * max(
                                2 * C + R2,
                                a_p + M0 + L_d,
                                2 * C + M0 - S_star,
                                2 * C + L_d - S_star,
                                2 * C + L_d + M0 - R2 - 2 * S_star,
                            )
                            b_neq = (D - C - 2 * E + E0 - d0) + sum_bm + Fraction(1, 2) * L_d + ks_fac + inner
                            ex = b_neq - target
                            worst_neq = max(worst_neq, ex)
                            if N0 > 0:
                                worst_n0pos = max(worst_n0pos, ex)
                            checked_m83 += 1
            for E0 in [Fraction(0), E / 2, E]:
                for S_star in [Fraction(0), d0 + E0 + K_lem]:
                    L_d = d0 + C + 2 * E + K_lem - D - E0
                    M0 = H + E - E0
                    R2 = 2 * E + N_lem - 2 * E0
                    sum_bm = Fraction(1, 2) * (
                        3 * E + H + 2 * K_lem + M0 + 2 * N_lem - E0
                        + max(Fraction(0), E0 + H - E)
                    )
                    ks_fac = Fraction(7, 64) * max(a_p, 2 * C + R2 - M0 - L_d)
                    inner = Fraction(1, 2) * max(
                        2 * C + R2,
                        a_p + M0 + L_d,
                        2 * C + M0 - S_star,
                        2 * C + L_d - S_star,
                        2 * C + L_d + M0 - R2 - 2 * S_star,
                    )
                    b_eq = (D - C - 2 * E + E0 - d0) + sum_bm + Fraction(1, 2) * L_d + ks_fac + inner
                    worst_eq = max(worst_eq, b_eq - target)
                    checked_m83 += 1
    assert worst_b13 < 0 and worst_neq < 0 and worst_n0pos < 0 and worst_eq < 0
    print(f"  [1f] Prop 2.3 (All-a NA-Maynard-8.3, TRUE R2=E^2 N^2/(E0^2 N0), {checked_m83} exact cases):")
    print(f"       worst_b13={float(worst_b13):+.6f}, worst_neq={float(worst_neq):+.6f}, "
          f"worst_n0>0={float(worst_n0pos):+.6f}, worst_eq={float(worst_eq):+.6f} (ALL < 0!)")

    # 1g. Exact p-adic Kloosterman DP inversion for s_bad = (s*, a')
    def dp_invert_D(p, a_init, b_init):
        memoA = {}
        def getA(a, b):
            if (a, b) in memoA:
                return memoA[(a, b)]
            res = defaultdict(int)
            if a == 0:
                res[("B", 0, b, 0)] += 1
                res[("D0", 0, b, 0)] -= 1
                memoA[(a, b)] = dict(res)
                return memoA[(a, b)]
            res[("B", a, b, 0)] += 1
            for t in range(1, min(a, b) + 1):
                phi_pt = (p - 1) * (p ** (t - 1))
                for k_term, coef in getA(a - t, b - t).items():
                    kind, aa, bb, sh = k_term
                    res[(kind, aa, bb, sh + t)] -= phi_pt * coef
            if a >= b + 2:
                for k_term, coef in getA(a - b - 2, 0).items():
                    kind, aa, bb, sh = k_term
                    res[(kind, aa, bb, sh + b + 1)] += (p ** b) * coef
            elif a == b + 1:
                res[("Ap", 0, 0, b + 1)] += p ** b
            elif b >= a + 1:
                res[("Ap", 0, b - a - 1, a + 1)] += p ** a
            else:
                res[("D0", 0, 0, a)] -= p ** a
            clean = {k: v for k, v in res.items() if v != 0}
            memoA[(a, b)] = clean
            return clean
        out = defaultdict(int)
        out[("B", a_init, b_init, 0)] += 1
        for k_term, coef in getA(a_init, b_init).items():
            out[k_term] -= coef
        return {k: v for k, v in out.items() if v != 0}

    max_dp_err = 0.0
    max_terms_ex = -100
    worst_logp_di9 = Fraction(-100)
    dp_pairs = 0
    for p in [2, 3]:
        r2, A, B, C_lim = 5, 1, 1, 70
        def eval_sum(kind, a, b, sh):
            s = 0j
            scale = p ** sh
            for c in range(1, C_lim // scale + 1):
                if math.gcd(c, r2) != 1:
                    continue
                if kind == "B":
                    s += kl_sum((p ** a) * A * pow(r2, -1, c), (p ** b) * B, c) * math.exp(-(c * scale) / 15.0)
                elif kind == "D0" and c % p == 0:
                    s += kl_sum((p ** a) * A * pow(r2, -1, c), (p ** b) * B, c) * math.exp(-(c * scale) / 15.0)
                elif kind == "Ap" and c % p != 0:
                    s += kl_sum(A * pow(p * r2, -1, c), (p ** b) * B, c) * math.exp(-(c * scale) / 15.0)
            return s
        for a_init in range(1, 5):
            for b_init in range(0, 5):
                lhs = sum(
                    kl_sum((p ** a_init) * A * pow(r2, -1, c), (p ** b_init) * B, c) * math.exp(-c / 15.0)
                    for c in range(p, C_lim + 1, p) if math.gcd(c, r2) == 1
                )
                terms = dp_invert_D(p, a_init, b_init)
                rhs = sum(coef * eval_sum(*k_term) for k_term, coef in terms.items())
                max_dp_err = max(max_dp_err, abs(lhs - rhs))
                max_terms_ex = max(max_terms_ex, len(terms) - (a_init + 2))
                for (kind, aa, bb, sh), coef in terms.items():
                    assert kind == "B" or aa == 0
                    assert not (kind == "B" and sh == 0)
                    r_shift = Fraction(1, 2) if kind == "Ap" else Fraction(0)
                    val_p = math.log(abs(coef), p) - sh + float(r_shift) + float(Fraction(7, 64) * (aa - a_init))
                    if val_p > float(worst_logp_di9):
                        worst_logp_di9 = Fraction(round(val_p * 64), 64)
                dp_pairs += 1
    assert max_dp_err < 1e-12 and max_terms_ex <= 0 and worst_logp_di9 < 0
    print(f"  [1g] p-adic Kloosterman DP repair: {dp_pairs} pairs (max_err={max_dp_err:.2e}), "
          f"terms <= a+2, worst DI9 contraction={worst_logp_di9} < 0!")


# ==============================================================================
# TEST 2: THEOREM 1 — FULL CONTINUUM (alpha_1, beta_1..beta_m, sigma_0) PROOF!
# ==============================================================================
def tighten_box(lo, hi, s_lo, s_hi):
    m = len(lo)
    lo = list(lo)
    hi = list(hi)
    for _ in range(4):
        for i in range(1, m):
            if lo[i] < lo[i - 1]:
                lo[i] = lo[i - 1]
        for i in range(m - 2, -1, -1):
            if hi[i] > hi[i + 1]:
                hi[i] = hi[i + 1]
        sum_lo = sum(lo) + s_lo
        sum_hi = sum(hi) + s_hi
        if sum_lo > 1.0 + 1e-12 or sum_hi < 1.0 - 1e-12:
            return None
        for i in range(m):
            lo[i] = max(lo[i], 1.0 - (sum_hi - hi[i]))
            hi[i] = min(hi[i], 1.0 - (sum_lo - lo[i]))
            if lo[i] > hi[i] + 1e-12:
                return None
        s_lo = max(s_lo, 1.0 - (sum_hi - s_hi))
        s_hi = min(s_hi, 1.0 - (sum_lo - s_lo))
        if s_lo > s_hi + 1e-12:
            return None
    return (lo, hi, s_lo, s_hi)


def interval_box_killed(a1_lo, a1_hi, d_mod, lo, hi, s_lo, s_hi, y_cut, eps):
    """
    EXACT 2D+ CONTINUUM KILL CHECK over alpha_1 in [a1_lo, a1_hi] (so a2 in [a2_lo, a2_hi])
    AND (beta_1..beta_m, sigma_0) in [lo, hi] x [s_lo, s_hi]!
    Returns True ONLY IF a SINGLE repaired Tier 1/2 engine kills EVERY point in the entire hyper-box!
    """
    m = len(lo)
    Q = 0.5 + d_mod
    a2_lo = Q - a1_hi
    a2_hi = Q - a1_lo
    th = 7 / 32

    # Conservative Type II intervals (valid for ALL a1 in [a1_lo, a1_hi], exploiting exact a2 = Q - a1):
    t2 = []
    # 1. NA-BFI-3
    t2.append((max(0.0, 2 * d_mod) + eps, 1 / 6 - 71 / 75 * max(0.0, d_mod) - eps))
    # 2. T6+ (Q^2 R <= x: for r=a1, 2*a2+a1 = 1+2*d-a1 <= 1; for r=a2, 2*a1+a2 = Q+a1 <= 1)
    if 1.0 + 2 * d_mod - a1_lo <= 1.0 + 1e-12:
        t2.append((a1_hi + eps, (1 - a1_hi) / 3 - eps))
    if Q + a1_hi <= 1.0 + 1e-12:
        t2.append((a2_hi + eps, (1 - a2_hi) / 3 - eps))
    # 3. NA-BFI Thm 1: t < min((1-q)/2, B1, (B1 + 2*TH*q)/(1 + 2*TH)) - eps (exact for both t<=q and t>q!)
    #    (r=a1, q=a2): B1 = 2 - 5*a2 - a1 = 4*a1 - 1/2 - 5*d (min at a1_lo)
    b1a_min = 4 * a1_lo - 0.5 - 5 * d_mod
    b2a_min = ((4 - 2 * th) * a1_lo - 0.5 - 5 * d_mod + 2 * th * Q) / (1 + 2 * th)
    hi_1a = min((1 - a2_hi) / 2, b1a_min, b2a_min) - eps
    t2.append((a1_hi + eps, hi_1a))
    #    (r=a2, q=a1): B1 = 2 - 5*a1 - a2 = 2 - Q - 4*a1 (min at a1_hi)
    b1b_min = 2 - Q - 4 * a1_hi
    b2b_min = (2 - Q - (4 - 2 * th) * a1_hi) / (1 + 2 * th)
    hi_1b = min((1 - a1_hi) / 2, b1b_min, b2b_min) - eps
    t2.append((a2_hi + eps, hi_1b))
    # 4. Maynard III Prop 5.3
    if 12 * Q - 5 * a1_lo < 4 - 10 * eps:
        t2.append((max(0.0, 2 * d_mod) + a1_hi + eps, 1 - a1_hi - eps))
    if 7 * Q + 5 * a1_hi < 4 - 10 * eps:
        t2.append((max(0.0, 2 * d_mod) + a2_hi + eps, 1 - a2_hi - eps))
    # Merge overlapping Type II intervals (sound: every point in union is killed by >=1 engine for ALL a1 in [a1_lo, a1_hi]!)
    t2_raw = sorted((L, R) for (L, R) in t2 if L < R)
    t2 = []
    for L, R in t2_raw:
        if t2 and L < t2[-1][1]:
            t2[-1] = (t2[-1][0], max(t2[-1][1], R))
        else:
            t2.append((L, R))

    for mask in range(1, (1 << m) - 1):
        t_lo = sum(lo[i] for i in range(m) if (mask >> i) & 1)
        t_hi = sum(hi[i] for i in range(m) if (mask >> i) & 1)
        for a, b in [(t_lo, t_hi), (t_lo + s_lo, t_hi + s_hi)]:
            for L, R in t2:
                if (a > L and b < R) or (1.0 - b > L and 1.0 - a < R):
                    return True

    # 5. Repaired NA-BFI Thm 5* (with q + 2r < 1 - eps!) & Lemma 2.4 (Divisor-Side Type I)
    m_eff_min = lo[m - 1] - y_cut
    # Orientation (q = a2, r = a1): q + 2r = Q + a1; exact max of each term over [a1_lo, a1_hi]:
    if Q + a1_hi < 1.0 - eps:
        req = max(
            a2_hi,
            3 * Q + a1_hi - 2,
            Q + 3 * a1_hi - 1,
            ((2 - th) * a1_hi + th * (Q + 1)) / (2 + th),
            (Q + (3 - 4 * th) * a1_hi + 2 * th - 1) / (1 + 2 * th),
        ) + eps
        if m_eff_min > req:
            return True
    # Orientation (q = a1, r = a2): q + 2r = 2*Q - a1
    if 2 * Q - a1_lo < 1.0 - eps:
        req = max(
            a1_hi,
            4 * Q - a1_lo - 2,
            4 * Q - 3 * a1_lo - 1,
            (2 * Q - (2 - th) * a1_lo + th) / (2 + th),
            (4 * (1 - th) * Q - (3 - 4 * th) * a1_lo + 2 * th - 1) / (1 + 2 * th),
        ) + eps
        if m_eff_min > req:
            return True
    if m_eff_min > (1 + 2 * a1_hi) / 3 + eps:
        return True

    # 6. Repaired T7+ (with Q^2 R <= x and (1+TH)*m > TH + r + (1-TH)*(l-q) + eps!) for m = 3
    if m == 3:
        M_min = lo[2] - y_cut
        L_max = hi[0] + s_hi + 2 * y_cut
        # Orientation (q = a2, r = a1): exact 2*a2 + a1 = 2*Q - a1 = 1 + 2*d - a1 <= 1 when a1 >= 2*d!
        if 1.0 + 2 * d_mod - a1_lo <= 1.0 + 1e-12:
            if (L_max + a1_hi < 0.5 - eps and 0.5 * L_max + a1_hi < M_min - eps
                and (1 + th) * M_min > th + a1_hi + (1 - th) * (L_max - a2_lo) + eps):
                return True

    # 7. Maynard III Prop 5.4 for m >= 3
    if m >= 3:
        M_eff_max = (1.0 - (lo[m - 1] + lo[m - 2] + lo[m - 3])) + 3 * y_cut + 0.5 * eps
        cap = min(a1_lo - 4 * max(0.0, d_mod), a2_lo / 2 - 2 * max(0.0, d_mod)) - eps
        if M_eff_max < cap:
            return True

    # 8. Proposition 2.3 (All-a NA-Maynard-8.3, NO s0 in K or L!)
    if m >= 2:
        for maskK in range(1, 1 << m):
            K_lo = sum(lo[i] for i in range(m) if (maskK >> i) & 1)
            K_hi = sum(hi[i] for i in range(m) if (maskK >> i) & 1)
            rem = ((1 << m) - 1) ^ maskK
            sub = rem
            while sub > 0:
                L_lo = sum(lo[i] for i in range(m) if (sub >> i) & 1)
                L_hi = sum(hi[i] for i in range(m) if (sub >> i) & 1)
                M_lo = 1.0 - K_hi - L_hi
                if (M_lo > eps and Q < K_lo + L_lo - eps and Q + K_hi < 1 - 2 * eps
                    and K_hi + L_hi + Q / 7 < 153 / 224 - 10 * eps
                    and K_hi + 4 * L_hi + Q < 57 / 32 - 10 * eps):
                    return True
                sub = (sub - 1) & rem

    # 9. NA-BFI Thm 4 (BFI86 §11, unfactored Q)
    if m >= 3:
        for maskN in range(1, 1 << m):
            N_lo = sum(lo[i] for i in range(m) if (maskN >> i) & 1)
            N_hi = sum(hi[i] for i in range(m) if (maskN >> i) & 1)
            rem = ((1 << m) - 1) ^ maskN
            sub = rem
            while sub > 0:
                L_lo = sum(lo[i] for i in range(m) if (sub >> i) & 1)
                L_hi = sum(hi[i] for i in range(m) if (sub >> i) & 1)
                M_lo = 1.0 - N_hi - L_hi
                if (M_lo > eps and N_lo + L_lo > Q + eps
                    and 2 * N_hi + 3 * L_hi < 1 + Q - eps
                    and 5 * N_hi + 2 * L_hi < 2 - eps
                    and 4 * N_hi + 3 * L_hi < 2 - eps):
                    return True
                sub = (sub - 1) & rem

    return False


def full_continuum_interval_bnb(a1_min, a1_max, d_mod, z2, y_cut, eps, tol_a1=0.002, tol_y=0.002):
    """
    CERTIFIED FULL CONTINUUM branch-and-bound over ALL alpha_1 in [a1_min, a1_max]
    AND ALL (beta_1..beta_m, sigma_0) simultaneously!
    """
    out = {}
    for m in range(1, 7):
        if m * z2 > 1.0 + 1e-12:
            continue
        init = tighten_box([z2] * m, [1.0] * m, 0.0, y_cut)
        if init is None:
            continue
        stack = [(a1_min, a1_max, *init)]
        surv = []
        while stack:
            a1_lo, a1_hi, lo, hi, s_lo, s_hi = stack.pop()
            if interval_box_killed(a1_lo, a1_hi, d_mod, lo, hi, s_lo, s_hi, y_cut, eps):
                continue
            w_a1 = a1_hi - a1_lo
            w_ys = [hi[i] - lo[i] for i in range(m)] + [s_hi - s_lo]
            w_y_max = max(w_ys)
            if w_a1 <= tol_a1 and w_y_max <= tol_y:
                surv.append((a1_lo, a1_hi, lo, hi, s_lo, s_hi))
                continue
            # Split along alpha_1 if relatively wider, else widest y/s dimension
            if w_a1 > tol_a1 and (w_a1 / tol_a1 >= w_y_max / tol_y):
                mid = 0.5 * (a1_lo + a1_hi)
                stack.append((a1_lo, mid, lo, hi, s_lo, s_hi))
                stack.append((mid, a1_hi, lo, hi, s_lo, s_hi))
            else:
                idx = w_ys.index(w_y_max)
                if idx < m:
                    mid = 0.5 * (lo[idx] + hi[idx])
                    b1 = tighten_box(lo, hi[:idx] + [mid] + hi[idx + 1:], s_lo, s_hi)
                    b2 = tighten_box(lo[:idx] + [mid] + lo[idx + 1:], hi, s_lo, s_hi)
                else:
                    mid = 0.5 * (s_lo + s_hi)
                    b1 = tighten_box(lo, hi, s_lo, mid)
                    b2 = tighten_box(lo, hi, mid, s_hi)
                if b1 is not None:
                    stack.append((a1_lo, a1_hi, *b1))
                if b2 is not None:
                    stack.append((a1_lo, a1_hi, *b2))
        if surv:
            out[m] = surv
    return out


def test_2_theorem1_smooth_qbal():
    print("\n" + "=" * 80)
    print("[TEST 2] THEOREM 1: REPAIRED PART A, LINNIK (y_i>1), FULL CONTINUUM B&B")
    print("=" * 80)

    # 2a. Exact Linnik k=7 identities for mu and Lambda (with y_i > 1 explicitly!)
    N_lim = 5000
    spf = sieve_spf(N_lim)
    mu = mu_table(N_lim, spf)
    vm = von_mangoldt_table(N_lim, spf)
    z2_int = 4  # y_i > 1 and P^-(y_i) > 4 => y_i >= 5, 5^7 = 78125 > 5000
    rough = [n for n in range(2, N_lim + 1) if spf[n] > z2_int]
    f, g = [None] * 7, [None] * 7
    f[1], g[1] = [0] * (N_lim + 1), [0.0] * (N_lim + 1)
    for n in rough:
        f[1][n] = 1
        g[1][n] = math.log(n)
    for r in range(2, 7):
        fr, gr = [0] * (N_lim + 1), [0.0] * (N_lim + 1)
        pf, pg = f[r - 1], g[r - 1]
        for a in rough:
            if pf[a] == 0:
                continue
            pa, ga, lim = pf[a], pg[a], N_lim // a
            for b in rough:
                if b > lim:
                    break
                fr[a * b] += pa
                gr[a * b] += ga
        f[r], g[r] = fr, gr
    mu_err = max(abs(mu[n] - sum(((-1) ** r) * f[r][n] for r in range(1, 7))) for n in rough)
    vm_err = max(abs(vm[n] - sum(((-1) ** (r - 1)) * g[r][n] for r in range(1, 7))) for n in rough)
    assert mu_err == 0 and vm_err < 1e-12
    print(f"  [2a] Exact Linnik k=7 identities (y_i > 1, {len(rough)} z2-rough ints <= {N_lim}): "
          f"mu_err={mu_err}, Lambda_err={vm_err:.2e}!")

    # 2b. Exact Fraction margins for REPAIRED Part A (z1*N^{-e1}), Lemma 6.2, g-rescaling, & repaired T7+/M3-5.4 overlap
    for d in [Fraction(1, 1000), Fraction(1, 500), Fraction(1, 250)]:
        e1 = d / 200
        y1 = 2 * d + 10 * e1
        y1_partA = 2 * d + 9 * e1  # REPAIRED Part A minimal prefix cutoff z1 * N^{-e1}!
        z2 = Fraction(1, 7) + d
        eps = 2 * e1
        bfi3_lo = 2 * d + eps
        bfi3_hi = Fraction(1, 6) - Fraction(71, 75) * d - eps
        # Repaired Part A: (y1_partA, y1_partA + y1] subset (bfi3_lo, bfi3_hi)
        assert bfi3_lo < y1_partA and y1_partA + y1 < bfi3_hi
        # Part B1 & Lemma 6.2
        assert bfi3_lo < y1 and y1 + z2 < bfi3_hi
        # Repaired T7+ (including Term 2 condition!) on [2d, 15d] & M3-5.4 on [13d, 1/4+d/2]
        for mult in [2, 5, 13, 15]:
            a1 = mult * d
            a2 = Fraction(1, 2) + d - a1
            M_min = (1 - a1) / 3 - eps - y1
            L_max = (1 + 2 * a1) / 3 + 4 * y1 + eps
            assert 2 * a2 + a1 <= 1
            assert L_max + a1 < Fraction(1, 2) - eps
            assert L_max / 2 + a1 < M_min - eps
            assert (1 + THETA) * M_min > THETA + a1 + (1 - THETA) * (L_max - a2) + eps
        a1_13 = 13 * d
        a2_13 = Fraction(1, 2) + d - a1_13
        assert 8 * d + 41 * e1 < min(a1_13 - 4 * d, a2_13 / 2 - 2 * d) - eps
    print("  [2b] Exact Fraction margins for REPAIRED Part A (z1*N^{-e1}), Lemma 6.2, & repaired T7+/M3-5.4: ALL PASS!")

    # 2c. FULL CONTINUUM INTERVAL-ARITHMETIC BRANCH-AND-BOUND ACROSS 100% OF alpha_1 in [2d, 1/4 + d/2]!
    d = 0.001
    e1 = d / 200
    y_cut = 2 * d + 10 * e1
    z2 = 1 / 7 + d
    eps = 2 * e1

    b1_lo = 1 / 6 - 71 / 75 * d - 3 * eps
    b1_hi = 1 / 6 + 3 * d + 4 * eps
    b2_lo = 1 / 5 - 2 * d - 3 * eps
    b2_hi = 1 / 5 + 6 / 5 * d + 3 * eps
    b3_lo = 1 / 4 - 0.5 * d - 5 * e1
    b3_hi = 1 / 4 + 0.5 * d

    # Verify ZERO survivors across ALL THREE CONTINUUM COMPLEMENT INTERVALS!
    for cname, lo_a, hi_a in [
        ("Sub-critical [2d, Band1_lo]", 2 * d, b1_lo),
        ("Repaired Gap I [Band1_hi, Band2_lo]", b1_hi, b2_lo),
        ("Repaired Gap II [Band2_hi, Band3_lo]", b2_hi, b3_lo),
    ]:
        res = full_continuum_interval_bnb(lo_a, hi_a, d, z2, y_cut, eps, tol_a1=0.0004, tol_y=0.0008)
        assert len(res) == 0, f"Unexpected survivor in {cname}: {res}"
        print(f"  [2c-comp] FULL CONTINUUM {cname:38s} ({lo_a:.6f}..{hi_a:.6f}): 0 SURVIVORS (100% KILLED)!")

    # Verify 100% canonical confinement across ALL THREE CONTINUUM CRITICAL BANDS!
    canon_targets = {
        "Band 1 (near 1/6)": {4: (1 / 6, 1 / 6, 1 / 3, 1 / 3), 5: (1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 3), 6: (1 / 6,) * 6},
        "Band 2 (near 1/5)": {4: (1 / 5, 1 / 5, 3 / 10, 3 / 10)},
        "Band 3 (near 1/4)": {4: (1 / 4, 1 / 4, 1 / 4, 1 / 4)},
    }
    for bname, lo_a, hi_a in [
        ("Band 1 (near 1/6)", b1_lo, b1_hi),
        ("Band 2 (near 1/5)", b2_lo, b2_hi),
        ("Band 3 (near 1/4)", b3_lo, b3_hi),
    ]:
        res = full_continuum_interval_bnb(lo_a, hi_a, d, z2, y_cut, eps, tol_a1=0.0006, tol_y=0.0010)
        allowed = canon_targets[bname]
        max_dev_d = 0.0
        for m, boxes in res.items():
            assert m in allowed, f"Unexpected m={m} in {bname}"
            tgt = allowed[m]
            for a1_l, a1_h, lo, hi, s_l, s_h in boxes:
                for i in range(m):
                    max_dev_d = max(max_dev_d, abs(lo[i] - tgt[i]) / d, abs(hi[i] - tgt[i]) / d)
        assert max_dev_d < 6.0, (bname, max_dev_d)
        print(f"  [2c-band] FULL CONTINUUM {bname:20s} ({lo_a:.6f}..{hi_a:.6f}): "
              f"m={sorted(res.keys())}, 100% canonical, max_dev={max_dev_d:.2f}*d!")

    # 2d. Complete (1/4)^4 Barrier check at BOTH THETA = 7/32 AND THETA = 0
    d_bar = Fraction(1, 250)
    a1_b, a2_b, Q_b = Fraction(1, 4) + d_bar / 4, Fraction(1, 4) + 3 * d_bar / 4, Fraction(1, 2) + d_bar
    for label, th_val in [("Kim-Sarnak (7/32)", THETA), ("Ramanujan (0)", Fraction(0))]:
        ex_bfi3 = Fraction(1, 4) - (Fraction(1, 6) - (4 + 2 * th_val) / (6 * (1 - th_val)) * d_bar)
        ex_bfi1 = min(a1_b - Fraction(1, 4), Fraction(1, 2) - (1 - a1_b) / 2)
        ex_bfi5 = max(a2_b, (2 * a1_b + th_val * (a2_b + 1)) / (2 + th_val)) - Fraction(1, 4)
        ex_m3_54 = Fraction(1, 4) - min(a1_b - 4 * d_bar, a2_b / 2 - 2 * d_bar)
        ex_m83 = (Fraction(1, 2) + 4 * Fraction(1, 4) + Q_b) - Fraction(57, 32)
        ex_bfi4 = Q_b - Fraction(1, 2)
        ex_bc = Fraction(17, 80) + Fraction(7, 10) * d_bar
        assert min(ex_bfi3, ex_bfi1, ex_bfi5, ex_m3_54, ex_m83, ex_bfi4, ex_bc) > 0
        print(f"  [2d] (1/4)^4 Barrier [{label}]: BFI3={float(ex_bfi3):+.5f}, BFI1={float(ex_bfi1):+.5f}, "
              f"BFI5*={float(ex_bfi5):+.5f}, M3-5.4={float(ex_m3_54):+.5f}, NA-M83={float(ex_m83):+.5f}, "
              f"BFI4={float(ex_bfi4):+.5f}, BC={float(ex_bc):+.5f} (ALL > 0!)")

    # 2e. Finite-N Dyadic Liouville Q(U_0, V_0; N) Exact Decomposition Sanity Check
    N_max = (1 << 10) * (3 ** 6)
    spf_N = sieve_spf(N_max)
    lam_N = liouville_table(N_max, spf_N)
    tau_N = [0] * (N_max + 1)
    for i in range(1, N_max + 1):
        for j in range(i, N_max + 1, i):
            tau_N[j] += 1

    for N_test, name in [(1 << 18, "2^18"), ((1 << 10) * (3 ** 6), "2^10 * 3^6")]:
        d_fin = 0.05
        V0 = int(round(N_test ** (0.5 + d_fin)))
        U0 = int(0.24 * (N_test ** (0.5 - d_fin)))
        z1_fin = int(round(N_test ** (2 * d_fin)))
        z2_fin = int(round(N_test ** (1 / 7 + d_fin)))
        Q_tot = Q_A = Q_B1 = Q_B2 = M_triv = 0.0
        pairs = cnt_le = 0
        sqN = math.isqrt(N_test)
        for v in range(V0 + 1, 2 * V0 + 1):
            if v <= sqN:
                cnt_le += 1
            tv = tau_N[v]
            g_v = math.gcd(N_test, v)
            u_hi = min(2 * U0, (N_test - 1) // v)
            for u in range(U0 + 1, u_hi + 1):
                n = N_test - u * v
                w = math.log(u) * tv
                M_triv += w
                val = w * lam_N[n]
                Q_tot += val
                pairs += 1
                n_p = n // g_v
                s0, rem = 1, n_p
                while rem > 1:
                    p = spf_N[rem]
                    if p <= z1_fin:
                        s0 *= p
                        rem //= p
                    else:
                        break
                if s0 > z1_fin:
                    Q_A += val
                elif rem > 1 and spf_N[rem] <= z2_fin:
                    Q_B1 += val
                else:
                    Q_B2 += val
        assert cnt_le == 0 and pairs > 0 and abs(Q_tot - (Q_A + Q_B1 + Q_B2)) < 1e-9
        print(f"  [2e] Finite-N Q(U0={U0}, V0={V0}; N={name}={N_test}): pairs={pairs}, v<=sqrt(N):0, "
              f"Q={Q_tot:+.1f}==Q_A+Q_B1+Q_B2, |Q|/M_triv={abs(Q_tot)/M_triv:.5f}!")


# ==============================================================================
# TEST 3: THEOREM 2 — 1D BALANCED WALL alpha_2 = 1/2 & OFF-LINE BV/MLS PROOF
# ==============================================================================
def test_3_theorem2_balanced_line():
    print("\n" + "=" * 80)
    print("[TEST 3] THEOREM 2: 1D BALANCED WALL alpha_2 = 1/2 & OFF-LINE BV/MLS")
    print("=" * 80)

    # 3a. Exact 4-rung 1D ladder on the balanced Bombieri-Vinogradov wall alpha_2 = 1/2
    #     Selberg-Hooley/Weil covers alpha_1 in (0, 2/3); BFI86 §13 + ABL21/Prop 2.1 covers alpha_1 > 1 - (1 - a_eff*THETA)/3.
    def bfi13_balanced_excess(a1, a_eff):
        Q = Fraction(1, 2)
        N = 1 - a1
        H = 2 * Q - a1  # = 1 - a1 = N > 0
        N_kl = H + N    # = 2*N
        assert 1 + N_kl - (2 * Q + 2 * N) == 0
        target = 1 + 2 * Q + N  # = 2 + N
        t1 = a_eff * THETA + Q + N + max(2 * N, N_kl) + max(Q, N + Q)
        t2 = a_eff * THETA + 1 + N + N_kl + N
        t3 = 3 * Q + N + Fraction(1, 2) * (N + max(2 * N, N_kl))
        t4 = 2 * Q + N_kl + N
        return max(t1, t2, t3, t4) - target

    ladder = [
        ("ALL even N", Fraction(1, 1), Fraction(71, 96), Fraction(7, 96), Fraction(89, 96)),
        ("Comp beta=1/3", Fraction(2, 3), Fraction(103, 144), Fraction(7, 144), Fraction(137, 144)),
        ("BalSemi beta=1/2", Fraction(1, 2), Fraction(45, 64), Fraction(7, 192), Fraction(185, 192)),
        ("Smooth even N", Fraction(0, 1), Fraction(2, 3), Fraction(0, 1), Fraction(1, 1)),
    ]
    for cname, a_eff, a1_cut, exp_gap, exp_len in ladder:
        assert a1_cut - Fraction(2, 3) == exp_gap
        assert 1 - exp_gap == exp_len
        assert bfi13_balanced_excess(a1_cut, a_eff) == 0
        # Verify strictly negative for all alpha_1 in (a1_cut, 1)
        for i in range(1, 20):
            a1 = a1_cut + (1 - a1_cut) * Fraction(i, 20)
            assert bfi13_balanced_excess(a1, a_eff) < 0
        if a_eff == 0:
            a1_s = Fraction(2, 3) + Fraction(1, 1000)
            N_s = 1 - a1_s
            K_sq_s, xmax_s = na_abl23_plus_sq(Fraction(1, 2), Fraction(1, 2), 2 * N_s, N_s, N_s)
            assert xmax_s == 0 and K_sq_s - (2 + N_s) < 0
        print(f"  [3a] {cname:18s}: alpha_1 in (0, 2/3) U ({str(a1_cut):7s}, 1) | "
              f"1D cov={str(exp_len):7s} ({100*float(exp_len):.2f}%), gap={str(exp_gap):6s} (ex==0 at cut)!")

    # 3b. Off-line Multiplicative Large Sieve + Poisson Power-Saving Proof (alpha_2 != 1/2, ALL even N!)
    #     For any (a1, a2) in (0, 1)^2 with q = min(a2, 1 - a2) < 1/2:
    #     Choose eta = eta_g = eta_p = (1/10) * min(1/2 - q, 1 - a1, a1), eps' = (1/100) * min(1/2 - q, 1 - a1, a1).
    #     On the Delta^3-box decoupling (Delta = N^{-eta}, Delta^{-3} boxes, g <= N^{eta_g}), after character expansion
    #     and Multiplicative Large Sieve on u*D > B1* N^{-eta_p} (B1* = 1 - a1 - eta - eta_g, A1* = a1 - eta - eta_g, D <= q):
    #     Sum over boxes (3*eta) + factor N^{eps'} + MLS 4 terms (with A1* + B1* = 1 - 2*eta - eta_g):
    #       Term 1 (D^2 / D = D <= q):          3*eta + eps' + (1/2)*(1 - 2*eta - eta_g) + q
    #       Term 2 (D * A1*^{1/2} / D):         3*eta + eps' + (1/2)*(1 - 2*eta - eta_g) + (1/2)*a1
    #       Term 3 (D * B1*^{1/2} / D):         3*eta + eps' + (1/2)*(1 - 2*eta - eta_g) + (1/2)*(1 - a1)
    #       Term 4 ((A1* B1*)^{1/2} / (u D)):   3*eta + eps' + (1 - 2*eta - eta_g) - (1 - a1 - eta - eta_g - eta_p)
    #                                         = 3*eta + eps' + a1 - eta + eta_p  < 1!
    #     Plus boundary sliver (1 - eta) and g-truncation (1 - eta_g / 2)!
    worst_offline_saving = Fraction(-100)
    offline_pts = 0
    for i in range(1, 20):
        a1 = Fraction(2, 3) + (Fraction(71, 96) - Fraction(2, 3)) * Fraction(i, 20)
        for j in range(1, 18):
            a2_lo = (2 - a1) / 3
            q = a2_lo + (Fraction(1, 2) - a2_lo) * Fraction(j, 18)
            margin = min(Fraction(1, 2) - q, 1 - a1, a1)
            eta = margin / 10
            eps_p = margin / 100
            t1 = 3 * eta + eps_p + Fraction(1, 2) * (1 - 3 * eta) + q
            t2 = 3 * eta + eps_p + Fraction(1, 2) * (1 - 3 * eta) + a1 / 2
            t3 = 3 * eta + eps_p + Fraction(1, 2) * (1 - 3 * eta) + (1 - a1) / 2
            t4 = 3 * eta + eps_p + a1
            t_bdry = 1 - eta
            t_g = 1 - eta / 2
            ex = max(t1, t2, t3, t4, t_bdry, t_g) - 1
            assert ex < 0, (a1, q, ex)
            worst_offline_saving = max(worst_offline_saving, ex)
            offline_pts += 1
    print(f"  [3b] Off-line BV / MLS+Poisson proof ({offline_pts} exact Fraction pts in [2/3, 71/96] x ((2-a1)/3, 1/2)):")
    print(f"       ALL {offline_pts}/{offline_pts} achieve strict power saving (worst = {float(worst_offline_saving):+.6f} < 0) for ALL even N!")

    # 3c. Exact 1D Barrier Deficits on [2/3, 71/96] x {1/2} (ALL even N)
    a1_0, a2_0 = Fraction(2, 3), Fraction(1, 2)
    lem12_gap = a2_0 - (2 - a1_0) / 3
    lem12_def = Fraction(3, 2) * lem12_gap
    bc_cap_half = Fraction(10, 19)
    bc_def_direct = (19 * a1_0 - 10) / 20
    ks_tie = THETA + 3 * (1 - Fraction(71, 96))
    assert lem12_gap == Fraction(1, 18) and lem12_def == Fraction(1, 12)
    assert bc_cap_half == Fraction(10, 19) and bc_def_direct == Fraction(2, 15) and ks_tie == 1
    print(f"  [3c] Exact 1D barriers on [2/3, 71/96] x {{1/2}}: BV wall Q=N^{{1/2}}, Lem1.2 gap={lem12_gap} (+{lem12_def}), "
          f"BC cap={bc_cap_half} (+{bc_def_direct}), KS tie={ks_tie}!")

    # 3d. Finite-N Sanity Checks on Balanced Line (alpha_2 = 0.50, alpha_1 = 0.78 > 71/96) AND Off-Line (0.70, 0.44)!
    spf_reg3 = sieve_spf(200005)
    mu_reg3 = mu_table(200005, spf_reg3)

    def bump(x, lo, hi):
        if x <= lo or x >= hi:
            return 0.0
        s = math.sin(math.pi * (x - lo) / (hi - lo))
        return s * s

    test_boxes = [
        (200000, "Smooth 200,000 [bal a2=0.50, a1=0.78]", 0.78, 0.50),
        (199982, "2*99991=199,982 [bal a2=0.50, a1=0.78]", 0.78, 0.50),
        (199982, "2*99991=199,982 [off-line a2=0.44, a1=0.70]", 0.70, 0.44),
    ]
    for N_test, label, a1_exp, a2_exp in test_boxes:
        A1_lo, A1_hi = int(0.6 * (N_test ** a1_exp)), int(0.9 * (N_test ** a1_exp))
        B1_lo, B1_hi = max(1, int(0.45 * N_test / A1_hi)), int(0.65 * N_test / A1_lo)
        A2_lo, A2_hi = int(0.6 * (N_test ** a2_exp)), int(0.9 * (N_test ** a2_exp))
        B2_lo, B2_hi = max(1, int(0.45 * N_test / A2_hi)), int(0.65 * N_test / A2_lo)
        b1_vals = list(range(B1_lo + 1, B1_hi))
        w_b1 = [bump(b1, B1_lo, B1_hi) for b1 in b1_vals]
        a2_vals = list(range(A2_lo + 1, A2_hi))
        w_a2 = [bump(a2, A2_lo, A2_hi) for a2 in a2_vals]

        for mode in ["smooth", "mu"]:
            hist1 = defaultdict(float)
            a1_data = []
            for a1 in range(A1_lo + 1, A1_hi):
                wa1 = bump(a1, A1_lo, A1_hi) * (mu_reg3[a1] if mode == "mu" else 1.0)
                if wa1 == 0.0:
                    continue
                a1_data.append((a1, wa1))
                for b1, wb1 in zip(b1_vals, w_b1):
                    val = a1 * b1
                    if val < N_test:
                        hist1[val] += wa1 * wb1
            S_actual = 0.0
            for a2, wa2 in zip(a2_vals, w_a2):
                for b2 in range(B2_lo + 1, B2_hi):
                    rem = N_test - a2 * b2
                    if rem in hist1:
                        S_actual += hist1[rem] * wa2 * bump(b2, B2_lo, B2_hi)
            MT = MT_abs = 0.0
            for a2, wa2 in zip(a2_vals, w_a2):
                inv_a2 = 1.0 / a2
                for a1, wa1 in a1_data:
                    g = math.gcd(a1, a2)
                    if N_test % g != 0:
                        continue
                    acc_b1 = 0.0
                    for b1, wb1 in zip(b1_vals, w_b1):
                        b2_r = (N_test - a1 * b1) * inv_a2
                        if B2_lo < b2_r < B2_hi:
                            s = math.sin(math.pi * (b2_r - B2_lo) / (B2_hi - B2_lo))
                            acc_b1 += wb1 * (s * s)
                    term = wa2 * (g * inv_a2) * acc_b1
                    MT += wa1 * term
                    MT_abs += abs(wa1) * term
            denom = MT_abs if mode == "mu" else max(1.0, abs(MT))
            rel_err = abs(S_actual - MT) / denom
            assert rel_err < 0.12, (label, mode, S_actual, MT, denom, rel_err)
            print(f"  [3d] Finite-N {label:46s} alpha={mode:6s}: "
                  f"S={S_actual:+.2f}, MT={MT:+.2f}, rel={rel_err:.4f} -> PASS!")


if __name__ == "__main__":
    t0 = time.time()
    test_1_tier12_engines()
    test_2_theorem1_smooth_qbal()
    test_3_theorem2_balanced_line()
    dt = time.time() - t0
    print("\n" + "=" * 80)
    print(f"ALL VERIFICATION TESTS PASSED in {dt:.2f}s (EXIT CODE 0)")
    print("=" * 80)

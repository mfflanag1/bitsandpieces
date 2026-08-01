"""Independent exact recomputation of the three counterexamples.

Standard library only; all arithmetic in fractions.Fraction.  Written from the definitions
(Arin and Katsev 2014, Algorithm 1 and Theorem 9; Kohlberg 1971), not from the archived
verifier.  Candidate solution points are taken from the note and then *certified*:

* SD-prenucleolus: x = SD(v) iff every lower level set {S : F(S,x) <= a} is empty or
  balanced (Arin and Katsev 2014, Theorem 9).
* Prenucleolus: x = PN(v) iff every upper level set {S : v(S) - x(S) >= a} is empty or
  balanced (Kohlberg 1971; prenucleolus form).  For balanced games the prenucleolus lies in
  the core and equals the nucleolus.
* A collection is balanced iff every member lies in some minimal balanced subcollection
  (minimal balanced collections have linearly independent incidence vectors and a unique,
  strictly positive weight vector); the average of those weight vectors is then a strictly
  positive balancing vector, which is printed and re-checked.
* Exactness and the core: for n <= 4 the core vertices are enumerated exactly (all bases of
  n-1 tight coalition constraints plus efficiency), and v is exact iff for every S the
  minimum of x(S) over core vertices equals v(S).

Players are 1..n in the output; coalitions are bit masks internally (player i = bit i-1).
Run: python3 recompute.py   (writes recompute_output.json next to this file)
"""
from __future__ import annotations

import itertools
import json
import os
import sys
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("run without -O: the checks use assert")


# ---------------------------------------------------------------- basics

def members(S, n):
    return [i for i in range(n) if S >> i & 1]


def name(S, n):
    return "{" + ",".join(str(i + 1) for i in members(S, n)) + "}"


def mask(players):
    """players are 1-based"""
    m = 0
    for p in players:
        m |= 1 << (p - 1)
    return m


def xs(x, S):
    return sum((x[i] for i in range(len(x)) if S >> i & 1), F(0))


def game_from(n, table):
    """table: dict of 1-based tuples -> value; unspecified coalitions are 0."""
    v = [F(0)] * (1 << n)
    for k, val in table.items():
        v[mask(k)] = F(val)
    return v


def proper(n):
    return list(range(1, (1 << n) - 1))


def solve(A, b):
    """Unique solution of A z = b (A is m x k, m >= k) or None (rank < k or inconsistent)."""
    m, k = len(A), len(A[0])
    M = [[F(A[r][c]) for c in range(k)] + [F(b[r])] for r in range(m)]
    row = 0
    piv = []
    for c in range(k):
        p = next((r for r in range(row, m) if M[r][c] != 0), None)
        if p is None:
            return None
        M[row], M[p] = M[p], M[row]
        inv = 1 / M[row][c]
        M[row] = [a * inv for a in M[row]]
        for r in range(m):
            if r != row and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[row])]
        piv.append(c)
        row += 1
    if any(M[r][k] != 0 for r in range(row, m)):
        return None
    return [M[r][k] for r in range(k)]


# ---------------------------------------------------------------- balancedness

def balancing_weights(coll, n):
    """Strictly positive weights with sum lam_S 1_S = 1_N, or None if not balanced."""
    coll = sorted(set(coll))
    if not coll:
        return None
    minimal = []
    for size in range(1, n + 1):
        for sub in itertools.combinations(coll, size):
            A = [[1 if S >> i & 1 else 0 for S in sub] for i in range(n)]
            z = solve(A, [1] * n)
            if z is not None and all(t > 0 for t in z):
                minimal.append(dict(zip(sub, z)))
    covered = set().union(*[set(m) for m in minimal]) if minimal else set()
    if covered != set(coll):
        return None
    lam = {S: sum((m.get(S, F(0)) for m in minimal), F(0)) / len(minimal) for S in coll}
    assert all(w > 0 for w in lam.values())
    for i in range(n):
        assert sum(w for S, w in lam.items() if S >> i & 1) == 1
    return lam


# ---------------------------------------------------------------- core, exactness, convexity

def core_vertices(v, n):
    N = (1 << n) - 1
    rows = proper(n)
    verts = set()
    for basis in itertools.combinations(rows, n - 1):
        A = [[1 if S >> i & 1 else 0 for i in range(n)] for S in basis] + [[1] * n]
        b = [v[S] for S in basis] + [v[N]]
        x = solve(A, b)
        if x is None:
            continue
        if all(xs(x, S) >= v[S] for S in rows):
            verts.add(tuple(x))
    return sorted(verts)


def in_core(x, v, n):
    N = (1 << n) - 1
    return xs(x, N) == v[N] and all(xs(x, S) >= v[S] for S in proper(n))


def is_exact(v, n):
    V = core_vertices(v, n)
    assert V, "empty core"
    witnesses = {}
    for S in proper(n):
        best = min(V, key=lambda x: xs(x, S))
        if xs(best, S) != v[S]:
            return False, None
        witnesses[name(S, n)] = [str(t) for t in best]
    return True, witnesses


def is_convex(v, n):
    full = 1 << n
    return all(v[S | T] + v[S & T] >= v[S] + v[T] for S in range(full) for T in range(full))


# ---------------------------------------------------------------- SD satisfaction vector

def sd_satisfactions(v, x, n, sub=None):
    """Algorithm 1 of Arin-Katsev (2014) on the player set `sub` (mask; default N).
    Returns (F dict over proper nonempty coalitions of sub, list of stages)."""
    N = (1 << n) - 1 if sub is None else sub
    C = [S for S in range(1, N) if S & N == S]
    H = {}
    stages = []
    while len(H) < len(C):
        cand = {}
        for S in C:
            if S in H:
                continue
            inside = [T for T in H if T & S == T]
            sigma = 0
            for T in inside:
                sigma |= T
            f = {i: min(H[T] for T in inside if T >> i & 1) for i in members(sigma, n)}
            surplus = xs(x, S) - v[S]
            if sigma != S:
                cand[S] = (surplus - sum(f.values(), F(0))) / (bin(S).count("1") - bin(sigma).count("1"))
            else:
                cand[S] = surplus - sum(f.values(), F(0)) + max(f.values())
        m = min(cand.values())
        new = [S for S, c in cand.items() if c == m]
        for S in new:
            H[S] = m
        stages.append((m, new))
    return H, stages


def sd_certify(v, x, n, sub=None):
    """Theorem 9 of Arin-Katsev (2014): x = SD iff every lower level set is empty or balanced."""
    Fv, stages = sd_satisfactions(v, x, n, sub)
    N = (1 << n) - 1 if sub is None else sub
    assert xs(x, N) == v[N]
    levels = sorted(set(Fv.values()))
    certs = []
    k = bin(N).count("1")
    for a in levels:
        B = [S for S, val in Fv.items() if val <= a]
        # balancedness relative to the player set `sub`
        idx = members(N, n)
        Bloc = [sum(1 << idx.index(i) for i in members(S, n)) for S in B]
        lam = balancing_weights(Bloc, k)
        if lam is None:
            return False, None
        certs.append({"threshold": str(a),
                      "weights": {name(S, n): str(lam[Sl]) for S, Sl in zip(B, Bloc)}})
    table = [{"level": str(m), "coalitions": [name(S, n) for S in new]} for m, new in stages]
    return True, {"stages": table, "lower_level_sets": certs}


# ---------------------------------------------------------------- prenucleolus (Kohlberg)

def pn_certify(v, x, n):
    N = (1 << n) - 1
    assert xs(x, N) == v[N]
    e = {S: v[S] - xs(x, S) for S in proper(n)}
    levels = sorted(set(e.values()), reverse=True)
    certs = []
    for a in levels:
        B = [S for S, val in e.items() if val >= a]
        lam = balancing_weights(B, n)
        if lam is None:
            return False, None
        certs.append({"threshold": str(a), "weights": {name(S, n): str(w) for S, w in lam.items()}})
    return True, {"max_excess": str(levels[0]), "upper_level_sets": certs}


# ---------------------------------------------------------------- permutation games

def permutation_game(K):
    n = len(K)
    v = [F(0)] * (1 << n)
    for S in range(1, 1 << n):
        mem = members(S, n)
        v[S] = F(max(sum(K[i][j] for i, j in zip(mem, perm))
                     for perm in itertools.permutations(mem)))
    return v


# ---------------------------------------------------------------- the three results

def fr(xs_):
    return [str(t) for t in xs_]


def result1():
    """SD-prenucleolus is not coalitionally monotonic on exact games (n=4)."""
    n = 4
    v = game_from(n, {(2, 3): 1, (1, 2, 3): 1, (2, 4): 13, (1, 2, 4): 15, (1, 3, 4): 14,
                      (2, 3, 4): 13, (1, 2, 3, 4): 30})
    w = list(v)
    w[mask((1, 3, 4))] += 1
    xv = [F(53, 12), F(19, 4), F(15, 4), F(205, 12)]
    xw = [F(35, 8), F(33, 8), F(33, 8), F(139, 8)]
    ev, wit_v = is_exact(v, n)
    ew, wit_w = is_exact(w, n)
    assert ev and ew
    assert not is_convex(v, n) and not is_convex(w, n)
    okv, cv = sd_certify(v, xv, n)
    okw, cw = sd_certify(w, xw, n)
    assert okv and okw
    assert in_core(xv, v, n) and in_core(xw, w, n)
    loss = xv[0] - xw[0]
    assert loss == F(1, 24)
    # superadditivity of both games
    sup = all(g[S | T] >= g[S] + g[T] for g in (v, w) for S in range(16) for T in range(16) if S & T == 0)
    assert sup
    return {
        "claim": "SD-prenucleolus not coalitionally monotonic on exact games, n=4",
        "v_nonzero": {name(S, n): str(v[S]) for S in range(1, 16) if v[S]},
        "bump": "v' = v + 1 at {1,3,4}",
        "exact_v": ev, "exact_v_prime": ew, "convex": False, "superadditive": sup,
        "core_vertices_v": [fr(x) for x in core_vertices(v, n)],
        "core_vertices_v_prime": [fr(x) for x in core_vertices(w, n)],
        "exactness_witnesses_v": wit_v, "exactness_witnesses_v_prime": wit_w,
        "SD_v": fr(xv), "SD_v_prime": fr(xw),
        "SD_v_certificate": cv, "SD_v_prime_certificate": cw,
        "player_1_loss": str(loss),
    }


def result2():
    """SD-prenucleolus not population monotonic on convex games (n=3)."""
    n = 3
    v = game_from(n, {(1, 2): 1, (2, 3): 1, (1, 2, 3): 2})
    assert is_convex(v, n)
    x = [F(1, 3), F(4, 3), F(1, 3)]
    ok, cert = sd_certify(v, x, n)
    assert ok
    sub = mask((2, 3))
    y = [F(0), F(1, 2), F(1, 2)]   # coordinate of player 1 unused
    oks, certs = sd_certify(v, y, n, sub=sub)
    assert oks
    assert y[2] > x[2]
    return {
        "claim": "SD-prenucleolus not population monotonic on convex games, n=3",
        "v_nonzero": {name(S, n): str(v[S]) for S in range(1, 8) if v[S]},
        "convex": True,
        "SD_v": fr(x), "SD_v_certificate": cert,
        "SD_subgame_23": fr(y[1:]), "SD_subgame_certificate": certs,
        "player_3": {"in_subgame_23": str(y[2]), "in_full_game": str(x[2])},
    }


def result3():
    """Nucleolus not pairwise monotonic on permutation games (n=4)."""
    K = [[0, 7, 0, 0], [1, 0, 0, 1], [1, 0, 0, 0], [0, 9, 1, 0]]
    K2 = [row[:] for row in K]
    K2[3][2] = 2   # raise k_43 (owner 4, recipient 3)
    n = 4
    v, w = permutation_game(K), permutation_game(K2)
    changed = [name(S, n) for S in range(1, 16) if v[S] != w[S]]
    assert changed == ["{3,4}", "{1,3,4}"] and all(w[S] - v[S] in (0, 1) for S in range(16))
    assert v[15] == w[15] == 11
    nv = [F(1, 2), F(33, 4), F(1, 2), F(7, 4)]
    nw = [F(2, 3), F(23, 3), F(1, 3), F(7, 3)]
    okv, cv = pn_certify(v, nv, n)
    okw, cw = pn_certify(w, nw, n)
    assert okv and okw and in_core(nv, v, n) and in_core(nw, w, n)
    assert nw[2] < nv[2]
    # total balancedness (every subgame core nonempty) via exact vertex enumeration
    def tb(g):
        for U in range(1, 16):
            k = bin(U).count("1")
            idx = members(U, n)
            h = [F(0)] * (1 << k)
            for T in range(1 << k):
                h[T] = g[sum(1 << idx[b] for b in range(k) if T >> b & 1)]
            if k > 1 and not core_vertices(h, k):
                return False
        return True
    assert tb(v) and tb(w)
    # SD sub-claim on the same instance
    sv = [F(1, 2), F(17, 2), F(1, 2), F(3, 2)]
    sw = [F(3, 4), F(31, 4), F(1, 4), F(9, 4)]
    oks, csv = sd_certify(v, sv, n)
    okt, csw = sd_certify(w, sw, n)
    assert oks and okt and sw[2] < sv[2]
    return {
        "claim": "nucleolus not pairwise monotonic on permutation games, n=4",
        "K": K, "K_raised": K2, "raised_entry": "k_43: 1 -> 2 (players 4 and 3)",
        "v": {name(S, n): str(v[S]) for S in range(1, 16)},
        "coalitions_changed": changed, "totally_balanced": True,
        "nucleolus_v": fr(nv), "nucleolus_v_raised": fr(nw),
        "nucleolus_v_certificate": cv, "nucleolus_v_raised_certificate": cw,
        "player_3": {"before": str(nv[2]), "after": str(nw[2])},
        "joint_payoff_34": {"before": str(nv[2] + nv[3]), "after": str(nw[2] + nw[3])},
        "SD_v": fr(sv), "SD_v_raised": fr(sw),
        "SD_v_certificate": csv, "SD_v_raised_certificate": csw,
    }


def regression():
    """The implementation against the worked examples of Arin-Katsev (2014, 2018)."""
    out = {}
    # 2014, Sect. 3.2: three-player table at x = (5,1,0)
    n = 3
    v = game_from(n, {(1, 3): 4, (1, 2): 4, (2, 3): -10, (1, 2, 3): 6})
    Fv, _ = sd_satisfactions(v, [F(5), F(1), F(0)], n)
    want = {"{3}": 0, "{2}": 1, "{1,2}": 1, "{1,3}": 1, "{1}": 5, "{2,3}": 11}
    assert {name(S, n): val for S, val in Fv.items()} == {k: F(val) for k, val in want.items()}
    out["AK2014_three_player_table"] = "reproduced"
    # 2014 Sect. 3.1 footnote 5: SD = (3,2,2,1)
    n = 4
    v = game_from(n, {(1, 3, 4): 1, (1, 2, 4): 1, (1, 2, 3): 4, (1, 2, 3, 4): 8})
    assert sd_certify(v, [F(3), F(2), F(2), F(1)], n)[0]
    assert not sd_certify(v, [F(2), F(2), F(2), F(2)], n)[0]
    out["AK2014_SD_3221"] = "reproduced (and (2,2,2,2) rejected)"
    # 2018 Examples 14.4-14.6: base game h (scaled Housman-Clark game)
    tab = {(1, 3): 2, (1, 4): 2, (2, 3): 2, (2, 4): 2, (1, 2, 3): 2, (1, 2, 4): 2,
           (1, 3, 4): 2, (2, 3, 4): 2, (1, 2, 3, 4): 4}
    h = game_from(n, tab)
    assert sd_certify(h, [F(1)] * 4, n)[0]
    hw = list(h)
    hw[mask((1, 2, 3))] = F(4)
    assert sd_certify(hw, [F(2), F(2), F(0), F(0)], n)[0]
    out["AK2018_Ex14_5_SD"] = "SD(v)=(1,1,1,1), SD(w)=(2,2,0,0) reproduced"
    # prior-art observations (not claims of Arin-Katsev): exactness of these games
    ex_h, _ = is_exact(h, n)
    ex_hw, _ = is_exact(hw, n)
    out["AK2018_Ex14_5_base_game_exact"] = ex_h
    out["AK2018_Ex14_5_raised_game_exact"] = ex_hw
    assert ex_h and not ex_hw
    core_hw = core_vertices(hw, n)
    assert core_hw == [(F(2), F(2), F(0), F(0))]          # one-point core
    untight = [name(S, n) for S in proper(n) if xs(core_hw[0], S) != hw[S]]
    out["AK2018_Ex14_5_raised_game_core"] = [fr(x) for x in core_hw]
    out["AK2018_Ex14_5_raised_game_untight_coalitions"] = untight
    # Ex 14.6: SD-prekernel {(a,a,2-a,2-a): 0<=a<=2}; check sample points
    samples = [F(0), F(1, 3), F(1, 2), F(1), F(3, 2), F(2)]
    for a in samples:
        x = [a, a, 2 - a, 2 - a]
        Fv, _ = sd_satisfactions(h, x, n)
        s = {(i, j): min(val for S, val in Fv.items() if S >> i & 1 and not S >> j & 1)
             for i in range(n) for j in range(n) if i != j}
        assert all(s[(i, j)] == s[(j, i)] for (i, j) in s)
    out["AK2018_Ex14_6_prekernel_samples"] = [str(a) for a in samples]
    out["AK2018_Ex14_6_game_exact"] = ex_h
    # prenucleolus check on a two-player game: equal split of the surplus
    n = 2
    g = game_from(n, {(1,): 1, (1, 2): 5})
    assert pn_certify(g, [F(3), F(2)], n)[0] and not pn_certify(g, [F(2), F(3)], n)[0]
    out["prenucleolus_two_player"] = "reproduced"
    return out


def main():
    out = {"regression": regression(),
           "result_1_SD_exact_coalitional": result1(),
           "result_2_SD_population_convex": result2(),
           "result_3_nucleolus_permutation_pairwise": result3()}
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "recompute_output.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=1)
    print("all three results recomputed and certified; regression tests passed")
    print(json.dumps(out["regression"], indent=1))


if __name__ == "__main__":
    main()

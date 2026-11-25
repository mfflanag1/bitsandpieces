#!/usr/bin/env python3
"""Exact and numerical checks of the terminating-Nash construction.

For random small finite two-player positive shortest-path games this script

  1. enumerates every pure stationary profile and every unilateral stationary
     deviation in exact rational arithmetic, and lists all terminal NE from s;
  2. records whether each player can cut the terminals from s (the open case
     of BEGV Conjectures 2/5 is when both can);
  3. computes a discounted stationary behavioural equilibrium of the game
     restricted to vertices that can reach a terminal (logit homotopy, then
     polishing of the equilibrium equations on the identified support:
     float least squares, then a 50-digit Newton refinement when it converges);
  4. checks the discount-free bound V <= C * sum_{k=1}^{n} K^k on it;
  5. polishes the same support at gamma = 1 to obtain potentials satisfying
     the limit identities (6)-(7) of the note, when that support survives;
  6. performs the rounding of the note (Section 4) from those potentials,
     and separately the finite-discount rounding from the gamma < 1 point;
  7. verifies in exact rational arithmetic, by brute force over all
     stationary deviations, that each rounded pure profile is a Nash
     equilibrium from s whose play reaches a terminal.

Steps 3 and 5 are floating point; a point is accepted only if its residual
is below 1e-11, and reduced-cost signs are read with tolerance 1e-9. Step 7, the conclusion being tested, is exact.

Usage: python3 check_construction.py random N SEED
       python3 check_construction.py hard N SEED      (only games where both players can cut)
       python3 check_construction.py fixtures FILE.json ...
"""
import itertools
import json
import math
import random
import sys
from fractions import Fraction

import numpy as np
import mpmath as mp

mp.mp.dps = 50
TOL = mp.mpf("1e-9")    # sign tolerance for reduced costs (polishing residual must be < 1e-11)


# ---------------------------------------------------------------- game model
# vertices 0..n-1 nonterminal (owner 0 or 1), n..n+T-1 terminal.
# arcs: list of (tail, head); costs[i][a] positive integers.

def random_game(rng, n, T, maxdeg, cmax):
    owners = [rng.randrange(2) for _ in range(n)]
    arcs = []
    for v in range(n):
        for _ in range(rng.randint(1, maxdeg)):
            arcs.append((v, rng.randrange(n + T)))   # loops, multi-arcs allowed
    costs = [[rng.randint(1, cmax) for _ in arcs] for _ in range(2)]
    return dict(n=n, T=T, owners=owners, arcs=arcs, costs=costs, start=0)


def out_arcs(g, v):
    return [a for a, (x, _) in enumerate(g["arcs"]) if x == v]


def can_reach_terminal(g, allowed=None):
    """Set of vertices with a path to a terminal using only allowed arcs."""
    n, T = g["n"], g["T"]
    R = set(range(n, n + T))
    changed = True
    while changed:
        changed = False
        for a, (x, y) in enumerate(g["arcs"]):
            if (allowed is None or a in allowed) and x not in R and y in R:
                R.add(x)
                changed = True
    return R


def strategies(g, i, verts=None):
    vs = [v for v in range(g["n"]) if g["owners"][v] == i and (verts is None or v in verts)]
    return vs, list(itertools.product(*[out_arcs(g, v) for v in vs]))


def play(g, prof):
    """prof: dict vertex->arc. Returns arc list of terminating play, or None."""
    v, seen, path = g["start"], set(), []
    while v < g["n"]:
        if v in seen:
            return None
        seen.add(v)
        a = prof[v]
        path.append(a)
        v = g["arcs"][a][1]
    return path


def cost(g, i, path):
    return sum(Fraction(g["costs"][i][a]) for a in path)


def is_terminal_ne(g, prof):
    """Exact brute force over all stationary unilateral deviations."""
    P = play(g, prof)
    if P is None:
        return False
    for i in range(2):
        base = cost(g, i, P)
        vs, S = strategies(g, i)
        for s in S:
            dev = dict(prof)
            dev.update(zip(vs, s))
            Q = play(g, dev)
            if Q is not None and cost(g, i, Q) < base:
                return False
    return True


def all_terminal_ne(g):
    v0, S0 = strategies(g, 0)
    v1, S1 = strategies(g, 1)
    out = []
    for a in S0:
        for b in S1:
            prof = dict(zip(v0, a)); prof.update(zip(v1, b))
            if is_terminal_ne(g, prof):
                out.append(prof)
    return out


def can_cut(g, i):
    vs, S = strategies(g, i)
    others = {a for a, (x, _) in enumerate(g["arcs"]) if x < g["n"] and g["owners"][x] != i}
    for s in S:
        allowed = others | set(s)
        if g["start"] not in can_reach_terminal(g, allowed):
            return True
    return False


# ------------------------------------------------- discounted fixed point

def values(g, Rset, p, gamma, arcsR, mpmode=False):
    """Discounted values of behavioural profile p (dict arc->prob) on R."""
    n = g["n"]
    idx = {v: k for k, v in enumerate(sorted(x for x in Rset if x < n))}
    m = len(idx)
    lib = mp if mpmode else None
    out = []
    for i in range(2):
        if mpmode:
            A = mp.eye(m); b = mp.matrix(m, 1)
        else:
            A = np.eye(m); b = np.zeros(m)
        for v, k in idx.items():
            for a in arcsR[v]:
                w = g["arcs"][a][1]
                b[k] += p[a] * g["costs"][i][a]
                if w in idx:
                    A[k, idx[w]] -= gamma * p[a]
        x = mp.lu_solve(A, b) if mpmode else np.linalg.solve(A, b)
        V = {v: x[k] for v, k in idx.items()}
        for t in range(n, n + g["T"]):
            V[t] = 0
        out.append(V)
    return out


def logit_homotopy(g, Rset, arcsR, gamma, lam_max=400.0):
    p = {}
    for v, al in arcsR.items():
        for a in al:
            p[a] = 1.0 / len(al)
    lam = 0.05
    while lam < lam_max:
        for _ in range(400):
            V = values(g, Rset, p, gamma, arcsR)
            newp = {}
            for v, al in arcsR.items():
                i = g["owners"][v]
                q = np.array([g["costs"][i][a] + gamma * V[i][g["arcs"][a][1]] for a in al])
                z = np.exp(-lam * (q - q.min()))
                z /= z.sum()
                for a, zz in zip(al, z):
                    newp[a] = zz
            diff = max(abs(newp[a] - p[a]) for a in p)
            for a in p:
                p[a] = 0.5 * p[a] + 0.5 * newp[a]
            if diff < 1e-12:
                break
        lam *= 1.25
    return p


def polish(g, Rset, arcsR, support, gamma, p0):
    """Newton on: value equations, owner indifference on support, simplex."""
    n = g["n"]
    verts = sorted(arcsR)
    unk = [("p", a) for v in verts for a in support[v]]
    unk += [("V", i, v) for i in range(2) for v in verts]
    pos = {u: k for k, u in enumerate(unk)}
    V0 = values(g, Rset, p0, gamma, arcsR)
    x0 = [p0[u[1]] if u[0] == "p" else V0[u[1]][u[2]] for u in unk]

    def unpack(x):
        p = {a: mp.mpf(0) for v in verts for a in arcsR[v]}
        V = [{t: mp.mpf(0) for t in range(n, n + g["T"])} for _ in range(2)]
        for u, k in pos.items():
            if u[0] == "p":
                p[u[1]] = x[k]
            else:
                V[u[1]][u[2]] = x[k]
        return p, V

    def F(*x):
        p, V = unpack(x)
        eqs = []
        for v in verts:
            eqs.append(sum(p[a] for a in support[v]) - 1)
            for i in range(2):
                eqs.append(V[i][v] - sum(p[a] * (g["costs"][i][a] + gamma * V[i][g["arcs"][a][1]])
                                         for a in support[v]))
            i = g["owners"][v]
            q = [g["costs"][i][a] + gamma * V[i][g["arcs"][a][1]] for a in support[v]]
            for k in range(1, len(q)):
                eqs.append(q[k] - q[0])
        return eqs

    # float least squares first (robust to rank deficiency from exact ties),
    # then try a 50-digit Newton refinement from there.
    from scipy.optimize import least_squares
    Ff = lambda x: np.array([float(e) for e in F(*[mp.mpf(float(t)) for t in x])])
    try:
        ls = least_squares(Ff, np.array([float(t) for t in x0]), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        xf = list(ls.x)
    except Exception:
        return None
    x = [mp.mpf(float(t)) for t in xf]
    try:
        xr = mp.findroot(F, x, tol=mp.mpf("1e-40"), maxsteps=60)
        xr = [xr[k] for k in range(len(unk))] if len(unk) > 1 else [xr]
        if max(abs(e) for e in F(*xr)) < max(abs(e) for e in F(*x)):
            x = xr
    except Exception:
        pass
    p, V = unpack(x)
    res = max(abs(e) for e in F(*x))
    if res > mp.mpf("1e-11"):
        return None
    return p, V, res


def equilibrium_check(g, arcsR, support, p, V, gamma):
    """Owner optimality (2)/(7) and positivity of supported probabilities."""
    worst = mp.mpf(0)
    for v, al in arcsR.items():
        i = g["owners"][v]
        for a in support[v]:
            if p[a] <= 0:
                return False, None
        for a in al:
            q = g["costs"][i][a] + gamma * V[i][g["arcs"][a][1]]
            worst = min(worst, q - V[i][v])
    return worst > -TOL, worst


# ------------------------------------------------------------ rounding

def rounding(g, arcsR, support, V, gamma):
    """Section 4 rounding (gamma = 1) or finite-discount rounding (gamma < 1).

    rho_i(e) = c_i(e) + gamma V_i(w) - V_i(v).
    First type: supported, nonowner rho <= 0. Second type: supported,
    nonowner rho >= 0. Returns pure profile on R or raises.
    """
    def rho(i, a):
        v, w = g["arcs"][a]
        return g["costs"][i][a] + gamma * V[i][w] - V[i][v]

    first, second = {}, {}
    for v in arcsR:
        j = 1 - g["owners"][v]
        f = [a for a in support[v] if rho(j, a) <= TOL]
        s = [a for a in support[v] if rho(j, a) >= -TOL]
        assert f and s, "sign selection failed"
        first[v] = min(f, key=lambda a: rho(j, a))
        second[v] = max(s, key=lambda a: rho(j, a))
    # follow first-type arcs from s
    v, seen, P = g["start"], set(), []
    while v < g["n"]:
        assert v not in seen, "first-type graph has a cycle from s"
        seen.add(v)
        P.append(first[v])
        v = g["arcs"][first[v]][1]
    prof = {v: (first[v] if v in seen else second[v]) for v in arcsR}
    return prof


def extend(g, prof):
    full = dict(prof)
    for v in range(g["n"]):
        if v not in full:
            full[v] = out_arcs(g, v)[0]
    return full


# ---------------------------------------------------------------- driver

def run_game(g):
    rec = {}
    n = g["n"]
    R = can_reach_terminal(g)
    rec["start_reaches"] = g["start"] in R
    if not rec["start_reaches"]:
        return rec
    rec["cut"] = [can_cut(g, 0), can_cut(g, 1)]
    ne = all_terminal_ne(g)
    rec["num_terminal_ne"] = len(ne)
    arcsR = {v: [a for a in out_arcs(g, v) if g["arcs"][a][1] in R] for v in range(n) if v in R}
    cmax = max(max(c) for c in g["costs"])
    K = max(max(g["costs"][0][a], g["costs"][1][a]) / min(g["costs"][0][a], g["costs"][1][a])
            for v in arcsR for a in arcsR[v])
    nR = len(arcsR)
    bound = cmax * sum(K ** k for k in range(1, nR + 1))
    rec["bound5"] = bound
    rec["discounted"] = {}
    best_p = None
    for gamma in ["0.9", "0.99", "0.999", "0.9999"]:
        gm = mp.mpf(gamma)
        p0 = logit_homotopy(g, R, arcsR, float(gm))
        support = {v: [a for a in arcsR[v] if p0[a] > 1e-6] for v in arcsR}
        out = polish(g, R, arcsR, support, gm, p0)
        r = {"support_size": sum(len(s) for s in support.values())}
        if out is None:
            r["polished"] = False
            rec["discounted"][gamma] = r
            continue
        p, V, res = out
        ok, worst = equilibrium_check(g, arcsR, support, p, V, gm)
        r.update(polished=True, residual=float(res), equilibrium=bool(ok),
                 maxV=float(max(V[i][v] for i in range(2) for v in arcsR)))
        r["within_bound5"] = r["maxV"] <= bound
        r["mixed"] = any(len(s) > 1 for s in support.values())
        if ok:
            try:
                prof = extend(g, rounding(g, arcsR, support, V, gm))
                r["finite_discount_round_is_terminal_ne"] = is_terminal_ne(g, prof)
            except AssertionError as exc:
                r["finite_discount_round_is_terminal_ne"] = False
                r["rounding_error"] = str(exc)
            best_p = (support, p)
        rec["discounted"][gamma] = r
    # limit identities (6)-(7) at gamma = 1 on the last good support
    if best_p is not None:
        support, p = best_p
        out = polish(g, R, arcsR, support, mp.mpf(1), {a: float(p[a]) for a in p})
        if out is not None:
            pl, Vl, res = out
            ok, worst = equilibrium_check(g, arcsR, support, pl, Vl, mp.mpf(1))
            rec["limit"] = {"residual": float(res), "satisfies_6_7": bool(ok)}
            if ok:
                prof = extend(g, rounding(g, arcsR, support, Vl, mp.mpf(1)))
                rec["limit"]["round_is_terminal_ne"] = is_terminal_ne(g, prof)
                rec["limit"]["mixed"] = any(len(s) > 1 for s in support.values())
                # the limit potentials do not depend on s: round from every live start
                allok = True
                for s0 in arcsR:
                    gs = dict(g, start=s0)
                    allok &= is_terminal_ne(gs, extend(gs, rounding(gs, arcsR, support, Vl, mp.mpf(1))))
                rec["limit"]["round_ok_from_every_live_start"] = bool(allok)
        else:
            rec["limit"] = {"residual": None, "satisfies_6_7": False}
    return rec


def load_fixture(path):
    """Convert {owners (-1 = terminal), edges, costs, start} to internal form."""
    d = json.load(open(path))
    own = d["owners"]
    nonterm = [v for v in range(len(own)) if own[v] >= 0]
    term = [v for v in range(len(own)) if own[v] < 0]
    relabel = {v: k for k, v in enumerate(nonterm + term)}
    return dict(n=len(nonterm), T=len(term), owners=[own[v] for v in nonterm],
                arcs=[(relabel[x], relabel[y]) for x, y in d["edges"]],
                costs=d["costs"], start=relabel[d.get("start", 0)])


def uniform_pure_ne_exists(g):
    """Is there a pure profile that is a terminal NE from every vertex of R?"""
    R = can_reach_terminal(g)
    starts = [v for v in range(g["n"]) if v in R]
    v0, S0 = strategies(g, 0)
    v1, S1 = strategies(g, 1)
    for a in S0:
        for b in S1:
            prof = dict(zip(v0, a)); prof.update(zip(v1, b))
            if all(is_terminal_ne(dict(g, start=s), prof) for s in starts):
                return True
    return False


def new_stats():
    return dict(games=0, start_reaches=0, both_cut=0, no_uniform_pure_ne=0, ne_exists=0,
                disc_points=0, disc_eq=0, disc_mixed=0, disc_bound_ok=0,
                disc_round_ok_gamma_ge_0_99=0, disc_points_gamma_ge_0_99=0,
                limit_ok=0, limit_mixed=0, limit_round_ok=0, limit_round_ok_all_starts=0, polish_failed=0, failures=[])


def accumulate(stats, g, rec, label):
    stats["games"] += 1
    if not rec["start_reaches"]:
        return
    stats["start_reaches"] += 1
    stats["both_cut"] += all(rec["cut"])
    stats["no_uniform_pure_ne"] += not rec["uniform"]
    stats["ne_exists"] += rec["num_terminal_ne"] > 0
    if rec["num_terminal_ne"] == 0:
        stats["failures"].append({"game": label, "why": "no terminal NE by brute force"})
    for gamma, r in rec["discounted"].items():
        stats["disc_points"] += 1
        if not r.get("polished"):
            stats["polish_failed"] += 1
        if r.get("equilibrium"):
            stats["disc_eq"] += 1
            stats["disc_mixed"] += r["mixed"]
            stats["disc_bound_ok"] += r["within_bound5"]
            if not r["within_bound5"]:
                stats["failures"].append({"game": label, "why": "bound (5) violated", "gamma": gamma})
            if gamma != "0.9":
                stats["disc_points_gamma_ge_0_99"] += 1
                if r["finite_discount_round_is_terminal_ne"]:
                    stats["disc_round_ok_gamma_ge_0_99"] += 1
                else:
                    stats["failures"].append({"game": label, "why": "finite-discount rounding not NE",
                                              "gamma": gamma})
    lim = rec.get("limit")
    if lim and lim["satisfies_6_7"]:
        stats["limit_ok"] += 1
        stats["limit_mixed"] += lim["mixed"]
        stats["limit_round_ok"] += lim["round_is_terminal_ne"]
        stats["limit_round_ok_all_starts"] += lim["round_ok_from_every_live_start"]
        if not lim["round_is_terminal_ne"]:
            stats["failures"].append({"game": label, "why": "limit rounding not NE"})


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "random"
    stats = new_stats()
    if mode == "fixtures":
        per = {}
        for path in sys.argv[2:]:
            g = load_fixture(path)
            rec = run_game(g)
            rec["uniform"] = uniform_pure_ne_exists(g)
            accumulate(stats, g, rec, path)
            per[path.split("/")[-1]] = {k: rec.get(k) for k in
                                        ("cut", "uniform", "num_terminal_ne", "limit")}
        stats["per_fixture"] = per
    else:
        N = int(sys.argv[2]); seed = int(sys.argv[3]); hard = mode == "hard"
        rng = random.Random(seed)
        made = 0
        while made < N:
            n = rng.randint(3, 6) if hard else rng.randint(2, 6)
            g = random_game(rng, n, rng.randint(1, 2), 3, rng.choice([2, 3, 9, 30]))
            if hard:
                # keep only games where both players can cut the terminals from s
                if g["start"] not in can_reach_terminal(g) or not (can_cut(g, 0) and can_cut(g, 1)):
                    continue
            rec = run_game(g)
            if rec["start_reaches"]:
                rec["uniform"] = uniform_pure_ne_exists(g)
            accumulate(stats, g, rec, g)
            made += 1
    print(json.dumps(stats, indent=1, default=str))


if __name__ == "__main__":
    main()

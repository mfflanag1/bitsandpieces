#!/usr/bin/env python3
"""Exact check of the two explicit games behind the five- and six-player lower bounds.

Each game is the lower envelope v(S) = min(g(S), h(S)) of two additive vectors.
The script recomputes both selections with a staged exact procedure in Z3's
rational optimizer (it shares no code with the other programs in this
package) and compares them with the vectors stated in the manuscript.
"""
import json
from fractions import Fraction as F
from pathlib import Path
import z3


def frac(v):
    v = z3.simplify(v)
    if z3.is_int_value(v):
        return F(v.as_long())
    return F(v.numerator_as_long(), v.denominator_as_long())


def game(g, h):
    n = len(g)
    val = {}
    for S in range(1, 1 << n):
        gs = sum(g[i] for i in range(n) if S >> i & 1)
        hs = sum(h[i] for i in range(n) if S >> i & 1)
        val[S] = min(gs, hs)
    return n, val


def core_constraints(y, n, val):
    cons = [z3.Sum(y) == val[(1 << n) - 1]]
    for S in range(1, (1 << n) - 1):
        cons.append(z3.Sum([y[i] for i in range(n) if S >> i & 1]) >= val[S])
    return cons


def optimum(cons, objective, maximize=True):
    opt = z3.Optimize()
    opt.add(*cons)
    handle = opt.maximize(objective) if maximize else opt.minimize(objective)
    assert opt.check() == z3.sat
    return frac(opt.upper(handle) if maximize else opt.lower(handle))


def lex_selection(n, val, leximin=True):
    y = [z3.Real(f"y{i}") for i in range(n)]
    base = core_constraints(y, n, val)
    fixed = {}
    while len(fixed) < n:
        free = [i for i in range(n) if i not in fixed]
        t = z3.Real("t")
        cons = base + [y[i] == z3.RealVal(str(fixed[i])) for i in fixed]
        cons += [(y[i] >= t) if leximin else (y[i] <= t) for i in free]
        level = optimum(cons, t, maximize=leximin)
        cons2 = base + [y[i] == z3.RealVal(str(fixed[i])) for i in fixed]
        cons2 += [(y[i] >= z3.RealVal(str(level))) if leximin else (y[i] <= z3.RealVal(str(level))) for i in free]
        newly = [i for i in free if optimum(cons2, y[i], maximize=leximin) == level]
        assert newly, "stage made no progress"
        for i in newly:
            fixed[i] = level
    return [fixed[i] for i in range(n)]


def in_core(point, n, val):
    if sum(point) != val[(1 << n) - 1]:
        return False
    return all(sum(point[i] for i in range(n) if S >> i & 1) >= val[S] for S in range(1, (1 << n) - 1))


CASES = {
    "n5": dict(g=(1, 0, 0, 1, 2), h=(0, 1, 3, 0, 0),
               lmin=(F(1, 2), F(1, 2), F(5, 4), F(1, 2), F(5, 4)),
               lmax=(F(1), F(0), F(1), F(1), F(1)), rho=F(1, 2)),
    "n6": dict(g=(4, 1, 1, 0, 0, 0), h=(0, 0, 0, 2, 2, 2),
               lmin=(F(8, 3),) + (F(2, 3),) * 5,
               lmax=(F(4, 3), F(1, 3), F(1, 3), F(4, 3), F(4, 3), F(4, 3)), rho=F(2, 3)),
}
out = {}
for name, c in CASES.items():
    n, val = game(c["g"], c["h"])
    T = val[(1 << n) - 1]
    x = lex_selection(n, val, True)
    z = lex_selection(n, val, False)
    rho = sum(abs(a - b) for a, b in zip(x, z)) / T
    out[name] = {
        "total": str(T),
        "singletons_zero": all(val[1 << i] == 0 for i in range(n)),
        "generators_in_core": in_core(list(map(F, c["g"])), n, val) and in_core(list(map(F, c["h"])), n, val),
        "lmin_computed": [str(v) for v in x],
        "lmax_computed": [str(v) for v in z],
        "lmin_matches_manuscript": tuple(x) == c["lmin"],
        "lmax_matches_manuscript": tuple(z) == c["lmax"],
        "stated_points_in_core": in_core(list(c["lmin"]), n, val) and in_core(list(c["lmax"]), n, val),
        "rho_computed": str(rho),
        "rho_matches_manuscript": rho == c["rho"],
    }
ok = all(v["lmin_matches_manuscript"] and v["lmax_matches_manuscript"] and v["rho_matches_manuscript"]
         and v["stated_points_in_core"] and v["singletons_zero"] and v["generators_in_core"] for v in out.values())
out["status"] = "PASS" if ok else "FAIL"
(Path(__file__).resolve().parents[1] / "output" / "lower_bound_games.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out, indent=2))

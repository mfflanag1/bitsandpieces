#!/usr/bin/env python3
"""Sanity controls for the two finite computations (not part of any proof).

(a) Independent count of five- and six-player configurations.
(b) Five players: the census program for the extremal configuration is
    infeasible at target 1/2 and feasible at target 49/100.
(c) Six players: the frozen formula for sign class (3,3,0), with the strict
    distance assertion replaced by the selections of the explicit game G(2,3),
    is satisfiable (the relaxation does not exclude the extremal game).
"""
import itertools, json, sys
from fractions import Fraction as F
from pathlib import Path
import z3

HERE = Path(__file__).resolve().parent
out = {}

# (a) count pairs of weak orders on n labelled players up to relabelling
def weak_orders(n):
    res = set()
    for f in itertools.product(range(n), repeat=n):
        levels = sorted(set(f))
        res.add(tuple(levels.index(v) for v in f))
    return res
for n in (5, 6):
    W = weak_orders(n)
    seen = set()
    for a in W:
        for b in W:
            seen.add(tuple(sorted(zip(a, b))))
    out[f"configurations_n{n}"] = len(seen)

# (b) five-player control
sys.path.insert(0, str(HERE / "s5close"))
sys.path.insert(0, str(HERE / "s5close" / "lib"))
import closecfg3
r, c, tbl = (3, 2), (1, 4), [[1, 2], [0, 2]]
out["s5_extremal_cfg_target_1_2_feasible"] = closecfg3.check3(r, c, tbl, F(1, 2), anchors=False)["feasible"]
res = closecfg3.check3(r, c, tbl, F(49, 100), anchors=False)
out["s5_extremal_cfg_target_49_100_feasible"] = res["feasible"]
out["s5_extremal_cfg_target_49_100_ratio"] = res.get("witness", {}).get("ratio")

# (c) six-player control
formula = HERE / "s6" / "certificates" / "strict_exchange_p3_n3_t0.smt2"
assertions = z3.parse_smt2_file(str(formula))
x = [z3.Real(f"equality_exchange_x_{i}") for i in range(6)]
z = [z3.Real(f"equality_exchange_z_{i}") for i in range(6)]
two_thirds = z3.RealVal("2/3")
kept, dropped = [], []
for a in assertions:
    strict = (z3.is_gt(a) and z3.eq(z3.simplify(a.arg(1)), two_thirds)) or \
             (z3.is_lt(a) and z3.eq(z3.simplify(a.arg(0)), two_thirds))
    if strict:
        dropped.append(a)
    else:
        kept.append(a)
out["s6_dropped_strict_distance_assertions"] = len(dropped)
# G(2,3) scaled to total one; players ordered P = (head, one, one), M = (b, b, b)
gx = [F(8, 18), F(2, 18), F(2, 18), F(2, 18), F(2, 18), F(2, 18)]
gz = [F(4, 18), F(1, 18), F(1, 18), F(4, 18), F(4, 18), F(4, 18)]
s = z3.Solver()
s.add(*kept)
s.add(*[x[i] == z3.RealVal(str(gx[i])) for i in range(6)])
s.add(*[z[i] == z3.RealVal(str(gz[i])) for i in range(6)])
out["s6_p3_n3_t0_with_G23_selections"] = str(s.check())
s2 = z3.Solver(); s2.add(*assertions)
out["s6_p3_n3_t0_original"] = str(s2.check())
(HERE.parent / "output" / "controls.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out, indent=2))

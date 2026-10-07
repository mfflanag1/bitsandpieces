#!/usr/bin/env python3
"""Exact, standard-library check of the twelve-owner example via LP duality.

Independent of verify_endpoint.py (which follows the written proof).  Here every
claimed maximum  max_{x in core} c.x = b  is certified by
  * a primal witness: an explicit core point x with c.x = b
    (all 4,095 nonempty coalition inequalities and efficiency checked), and
  * a dual certificate: integers mu and lambda_K >= 0 on coalition constraints
    with  c_i + sum_{K contains i} lambda_K = mu  for every player i  and
    mu*196 - sum_K lambda_K v(K) = b.
For x in the core this gives c.x = mu*x(N) - sum lambda_K x(K) <= mu*196 -
sum lambda_K v(K) = b.  The coalition worth is computed from the network as
min(source capacity, sink capacity), which is the s-t max-flow value of the
two-hop network s -> u -> t restricted to the coalition's arcs.

Input: endpoint_certificates.json (exact integers/fractions; produced by the
discovery script find_endpoint_certificates.py, not trusted).
Usage: python3 -B -O check_endpoint_certificates.py [--output FILE]
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

NAMES = ("P", "A", "G", "M", "B", "Q", "R", "D", "E", "F", "L", "N")
CAP = (2, 12, 46, 62, 75, 6, 10, 16, 22, 24, 56, 62)
T = 196
N = 12
FULL = (1 << N) - 1


def require(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def worth(mask: int) -> int:
    src = sum(CAP[i] for i in range(5) if mask >> i & 1)
    snk = sum(CAP[i] for i in range(5, N) if mask >> i & 1)
    return min(src, snk)


def pay(x, mask):
    return sum((x[i] for i in range(N) if mask >> i & 1), F(0))


def in_core(x) -> bool:
    return (len(x) == N and sum(x) == T
            and all(pay(x, m) >= worth(m) for m in range(1, 1 << N)))


U = tuple(map(F, (1, 6, 23, 31, 37, 3, 5, 8, 11, 12, 28, 31)))
V = tuple(map(F, (1, 5, 23, 31, 38, 3, 5, 8, 11, 12, 28, 31)))
Y = tuple(map(F, (0, 0, 0, 0, 0) + CAP[5:]))          # all-sink cut allocation
H = (1, 6, 23, 31, 38) + CAP[5:]


def check_cert(targets, cert) -> F:
    mu = F(cert["mu"])
    coef = [F(1) if i in targets else F(0) for i in range(N)]
    total = F(0)
    for row in cert["multipliers"]:
        mask, lam = row["mask"], F(row["lambda"])
        require(0 < mask <= FULL and lam >= 0, "bad multiplier")
        require(row["coalition"] == [NAMES[i] for i in range(N) if mask >> i & 1],
                "coalition label mismatch")
        require(row["worth"] == worth(mask), "stored worth differs from network value")
        for i in range(N):
            if mask >> i & 1:
                coef[i] += lam
        total += lam * worth(mask)
    require(all(c == mu for c in coef), "coefficient identity fails")
    bound = mu * T - total
    require(bound == F(cert["bound"]), "stated bound differs")
    return bound


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    here = Path(__file__).resolve().parent
    data = json.loads((here / "endpoint_certificates.json").read_text())
    require(tuple(data["capacities"]) == CAP and data["T"] == T, "fixture mismatch")
    require(worth(FULL) == T and sum(CAP[:5]) == 197 and sum(CAP[5:]) == 196, "totals")
    for name, x in (("U", U), ("V", V), ("Y", Y)):
        require(in_core(x), name + " is not a core point")
    objectives = {"x_P": [0], "x_A": [1], "x_G": [2], "x_M": [3], "x_B": [4],
                  "x_A+x_B": [1, 4], "sources": [0, 1, 2, 3, 4]}
    expected = {"x_P": 1, "x_A": 6, "x_G": 23, "x_M": 31, "x_B": 38,
                "x_A+x_B": 43, "sources": 98}
    results = {}
    for name, targets in objectives.items():
        b = check_cert(targets, data["certificates"][name])
        attained = [w for w, x in (("U", U), ("V", V))
                    if sum(x[i] for i in targets) == b]
        require(b == expected[name] and attained, name + ": not certified")
        results[name] = {"max_over_core": str(b), "attained_by": attained,
                         "dual_support": len(data["certificates"][name]["multipliers"])}
    # Sink ideals: x_j <= c_j from coalition N \ {j}; attained by Y.
    for j in range(5, N):
        require(T - worth(FULL ^ (1 << j)) == CAP[j] and Y[j] == CAP[j], "sink ideal")
        results["x_" + NAMES[j]] = {"max_over_core": str(CAP[j]), "attained_by": ["Y"],
                                    "dual_support": 1}
    require(sum(H[:5]) == 99 > 98, "incompatibility arithmetic")
    require(all(3 * U[i] >= H[i] for i in range(N)), "U does not protect H/3")
    # Negative control: a corrupted certificate must be rejected.
    bad = json.loads(json.dumps(data["certificates"]["sources"]))
    bad["bound"] = "97"
    try:
        check_cert([0, 1, 2, 3, 4], bad)
    except ValueError:
        rejected = True
    else:
        rejected = False
    require(rejected, "negative control accepted")
    report = {
        "status": "PASS",
        "core_points_checked": {"U": 4095, "V": 4095, "Y": 4095},
        "maxima": results,
        "ideal_vector_H": H,
        "source_ideal_sum": sum(H[:5]),
        "max_source_total_over_core": 98,
        "protected_subsidy_one_third": "0 (U >= H/3, U in core)",
        "negative_controls_rejected": 1,
        "certificate_sha256": hashlib.sha256(
            (here / "endpoint_certificates.json").read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    text = json.dumps(report, indent=1) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()

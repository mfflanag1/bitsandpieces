#!/usr/bin/env python3
"""Exact checks for Section 5; Python standard library only.

Checks a finite set of examples, not the universal theorem or its novelty.
Action order in the implementation is BUY, REJECT so the first-coordinate
floor rule in the paper rounds the probability of purchase down.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import csv
import hashlib
import json


BUY, REJECT = 0, 1
STATES = (0, 2)
PRIOR = {v: F(1, 2) for v in STATES}
C = F(2)
UTILITY = {v: (F(v - 1), F(0)) for v in STATES}
REVENUE = (F(1), F(0))
# Each row is the current action; each column is the target action.
ALPHA = {0: ((F(0), F(1)), (F(0), F(0))),
         2: ((F(0), F(0)), (F(1), F(0)))}


def dot(left, right):
    return sum((x * y for x, y in zip(left, right)), F(0))


def kernel(v, flow=C):
    return tuple(tuple(ALPHA[v][a][target] / flow if target != a else
                       F(1) - sum(ALPHA[v][a][j] / flow
                                  for j in range(2) if j != a)
                       for target in range(2)) for a in range(2))


def successor(mixture, v, flow=C):
    matrix = kernel(v, flow)
    return tuple(sum(mixture[a] * matrix[a][j] for a in range(2))
                 for j in range(2))


def pure_virtual(v, a):
    return REVENUE[a] + sum(ALPHA[v][a][j] *
                           (UTILITY[v][j] - UTILITY[v][a])
                           for j in range(2) if j != a)


def virtual(mixture, next_mixture, v, flow=C):
    return dot(mixture, REVENUE) + flow * (
        dot(next_mixture, UTILITY[v]) - dot(mixture, UTILITY[v]))


def round_first(mixture, denominator):
    numerator = (mixture[0] * denominator).__floor__()
    p = F(numerator, denominator)
    return (p, 1 - p)


def rational_json(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {str(k): rational_json(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [rational_json(v) for v in value]
    return value


def verify():
    groups = {}
    def check(group, condition, detail):
        groups[group] = groups.get(group, 0) + 1
        if not condition:
            raise AssertionError(f"{group}: {detail}")

    original_rows = {v: tuple(pure_virtual(v, a) for a in range(2))
                     for v in STATES}
    check("original_dual", original_rows == {0: (F(2), F(0)),
                                             2: (F(1), F(1))}, "rows")
    original_guarantee = sum(PRIOR[v] * REVENUE[max(
        range(2), key=lambda a: UTILITY[v][a])] for v in STATES)
    dual_value = sum(PRIOR[v] * min(original_rows[v]) for v in STATES)
    check("original_dual", dual_value == original_guarantee == F(1, 2),
          "guarantee equals certificate")
    c1_rows = {v: [] for v in STATES}
    for v in STATES:
        for p in (F(0), F(1)):
            mixture = (p, 1-p)
            next_mixture = successor(mixture, v, F(1))
            check("minimal_flow_alternative", next_mixture[0] == F(v//2),
                  (v, p))
            c1_rows[v].append(virtual(mixture, next_mixture, v, F(1)))
    c1_certificate = sum(PRIOR[v] * min(c1_rows[v]) for v in STATES)
    check("minimal_flow_alternative", c1_certificate == original_guarantee,
          "exact two-action certificate")
    for v in STATES:
        for row in kernel(v):
            check("kernels", sum(row) == 1 and min(row) >= 0, "stochastic")
        check("kernels", all(kernel(v)[a][a] > 0 for a in range(2)),
              "positive diagonal")

    grid_results = []
    table = []
    for m in range(1, 33):
        rows = {v: [] for v in STATES}
        l1_errors = []
        for k in range(m + 1):
            p = F(k, m)
            mixture = (p, 1 - p)
            local = {"p": p}
            for v in STATES:
                exact = successor(mixture, v)
                closed_form = p / 2 if v == 0 else (1 + p) / 2
                check("kernel_formula", exact[0] == closed_form, (m, k, v))
                exact_row = virtual(mixture, exact, v)
                check("multilinear_identity", exact_row == dot(
                    mixture, original_rows[v]), (m, k, v))
                rounded = round_first(exact, m)
                error = sum(abs(x - y) for x, y in zip(rounded, exact))
                l1_errors.append(error)
                graph_row = virtual(mixture, rounded, v)
                rows[v].append(graph_row)
                formula = (F(3*k - 2*(k//2), m) if v == 0 else
                           F(2*((m+k)//2) - k, m))
                check("virtual_row_formula", graph_row == formula, (m, k, v))
                check("pointwise_error_bound", graph_row >= exact_row - C*error/2,
                      (m, k, v))
                local[f"tau_{v}"] = rounded[0]
                local[f"Lambda_{v}"] = graph_row
            if m == 4:
                table.append(local)
        certificate = sum(PRIOR[v] * min(rows[v]) for v in STATES)
        check("grid_minima", min(rows[0]) == 0 and min(rows[2]) == F(m-1, m), m)
        check("grid_certificate", certificate == F(m-1, 2*m), m)
        check("grid_error", max(l1_errors) == F(1, m), m)
        check("guarantee_and_bound", certificate <= original_guarantee and
              certificate >= original_guarantee - F(1, m), m)
        grid_results.append({"denominator": m, "actions": m+1,
                             "certificate": certificate,
                             "guarantee": original_guarantee,
                             "max_l1_error": max(l1_errors),
                             "theorem_lower_bound": original_guarantee - F(1, m)})

    expected_table = [
        (F(0), F(0), F(1,2), F(0), F(1)),
        (F(1,4), F(0), F(1,2), F(3,4), F(3,4)),
        (F(1,2), F(1,4), F(3,4), F(1), F(1)),
        (F(3,4), F(1,4), F(3,4), F(7,4), F(3,4)),
        (F(1), F(1,2), F(1), F(2), F(1)),
    ]
    actual_table = [tuple(row[key] for key in
                         ("p", "tau_0", "tau_2", "Lambda_0", "Lambda_2"))
                    for row in table]
    check("printed_table", actual_table == expected_table, "m=4")

    mixture = (F(0), F(1))
    history = []
    for t in range(42):
        r = t // 2
        expected = F(2 if t % 2 == 0 else 1, 3) * (1 - F(1, 4**r))
        check("alternating_history", mixture[0] == expected, t)
        history.append({"t": t, "purchase_probability": mixture[0]})
        mixture = successor(mixture, 0 if t % 2 == 0 else 2)

    return rational_json({
        "status": "PASS", "arithmetic": "fractions.Fraction; no floating point",
        "scope": "Exact posted-price example, m=1..32 and t=0..41. Universal claims use the written proofs.",
        "checks": groups, "total_checks": sum(groups.values()),
        "action_order": ["buy", "reject"],
        "kernels": {v: kernel(v) for v in STATES},
        "original_virtual_rows": original_rows,
        "original_guarantee": original_guarantee,
        "minimal_flow_alternative": {"flow": F(1), "actions": [F(0), F(1)],
                                      "certificate": c1_certificate,
                                      "virtual_rows_reject_buy": c1_rows},
        "grid_results": grid_results, "denominator_4_table": table,
        "alternating_history": history,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="Optional JSON receipt path (default: stdout only)")
    parser.add_argument("--table", type=Path, help="Optional exact denominator-4 CSV")
    args = parser.parse_args()
    result = verify()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    if args.table:
        with args.table.open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=(
                "p", "tau_0", "tau_2", "Lambda_0", "Lambda_2"))
            writer.writeheader()
            writer.writerows(result["denominator_4_table"])
    print(json.dumps({key: result[key] for key in
                      ("status", "total_checks", "checks", "script_sha256")}, indent=2))


if __name__ == "__main__":
    main()

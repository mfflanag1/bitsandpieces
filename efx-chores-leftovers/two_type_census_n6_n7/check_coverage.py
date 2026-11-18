"""Independent re-check of the six- and seven-agent two-type bi-valued census.

For each cell (n agents, first group of size a, m chores) the file
original/g2d/n{n}-m{m}-a{a}/witnesses.tsv lists labelled allocations, one per line:
    k0 k1 k2 k3 owners
where k_t is the number of chores of type t and `owners` gives the owner (one digit) of
each chore, chores listed type 0 first, then type 1, 2, 3.
Types: 0 = costs r to everyone, 1 = costs 1 to agents 0..a-1 and r to the others,
2 = costs 1 to agents a..n-1 and r to the others, 3 = costs 1 to everyone.

For each witness this script computes, with exact fractions, the closed set of r >= 2 at
which the allocation is EFX (for all i != j and every chore e in X_i:
c_i(X_i) - c_i(e) <= c_i(X_j)). It then checks that, for every weak composition
(k0,k1,k2,k3) of m, the union of the witness intervals covers all of [2, infinity).

This re-implements the check from the written specification only; it shares no code with
original/g2d_verify.py. Usage: python3 check_coverage.py
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CELLS = [(6, m, a) for m in range(13, 19) for a in (1, 2, 3)] + \
        [(7, m, a) for m in range(15, 21) for a in (1, 2, 3)]


def cheap(t, agent, a):
    return t == 3 or (t == 1 and agent < a) or (t == 2 and agent >= a)


def efx_interval(n, a, k, owners):
    """Closed interval [lo, hi] (hi=None for infinity) of r >= 2 where EFX holds, or None."""
    types = [t for t in range(4) for _ in range(k[t])]
    assert len(types) == len(owners)
    bundles = [[] for _ in range(n)]
    for t, o in zip(types, owners):
        bundles[o].append(t)
    lo, hi = Fraction(2), None
    for i in range(n):
        # cost of bundle j to agent i is L[j] + H[j] * r
        L = [sum(cheap(t, i, a) for t in b) for b in bundles]
        H = [len(b) - L[j] for j, b in enumerate(bundles)]
        for t in set(bundles[i]):
            le, he = (1, 0) if cheap(t, i, a) else (0, 1)
            for j in range(n):
                if j == i:
                    continue
                A = L[i] - le - L[j]
                B = H[i] - he - H[j]
                # need A + B r <= 0
                if B == 0:
                    if A > 0:
                        return None
                elif B > 0:
                    bound = Fraction(-A, B)
                    hi = bound if hi is None else min(hi, bound)
                else:
                    lo = max(lo, Fraction(A, -B))
    if hi is not None and hi < lo:
        return None
    return lo, hi


def covers(intervals):
    right = Fraction(2)
    for lo, hi in sorted(intervals, key=lambda x: x[0]):
        if lo > right:
            return False
        if hi is None:
            return True
        right = max(right, hi)
    return False


def main():
    summary = []
    ok_all = True
    for n, m, a in CELLS:
        path = HERE / "original" / "g2d" / f"n{n}-m{m}-a{a}" / "witnesses.tsv"
        comps = {(x, y, z, m - x - y - z) for x in range(m + 1) for y in range(m + 1 - x)
                 for z in range(m + 1 - x - y)}
        got = {c: [] for c in comps}
        rows = bad_rows = 0
        for line in path.read_text().split("\n"):
            if not line.strip():
                continue
            parts = line.split()
            k = tuple(int(x) for x in parts[:4])
            owners = [int(ch) for ch in parts[4]]
            rows += 1
            if k not in got or len(owners) != m or any(not 0 <= o < n for o in owners):
                bad_rows += 1
                continue
            iv = efx_interval(n, a, k, owners)
            if iv is None:
                bad_rows += 1
                continue
            got[k].append(iv)
        uncovered = [c for c in comps if not covers(got[c])]
        ok = not uncovered and bad_rows == 0
        ok_all &= ok
        summary.append(dict(n=n, m=m, first_group=a, compositions=len(comps), witnesses=rows,
                            witnesses_never_EFX_on_r_ge_2=bad_rows,
                            uncovered_compositions=len(uncovered), ok=ok))
        print(f"{'PASS' if ok else 'FAIL'} n={n} m={m} groups={a}+{n-a}: {len(comps)} compositions, "
              f"{rows} witnesses, {len(uncovered)} uncovered, {bad_rows} unusable rows", flush=True)
    total = dict(cells=len(summary), compositions=sum(s["compositions"] for s in summary),
                 witnesses=sum(s["witnesses"] for s in summary), all_ok=ok_all, cells_detail=summary)
    (HERE / "check_coverage_output.json").write_text(json.dumps(total, indent=1) + "\n")
    print("ALL PASS" if ok_all else "SOME CELLS FAILED", total["compositions"], "compositions,",
          total["witnesses"], "witnesses")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()

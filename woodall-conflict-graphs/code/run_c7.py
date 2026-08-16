"""Driver: validate the exact encoder on controls, then hunt C-bar-7."""
import sys, time
from c7_exact import (ExactEncoder, verify_candidate,
                      cbar7_family, k4_family, hub_w5_family,
                      book_family, single_family, k33_family)


def run_one(name, fam, Nrange, allow_multi=False, expect=None, verbose=False,
            max_rounds=1500, time_budget=60, stop_on_sat=True):
    m, r, cuts = fam()
    print(f"\n=== {name}  (m={m} hole arcs, r={r} cuts) expect={expect} ===")
    for N in Nrange:
        t0 = time.time()
        enc = ExactEncoder(m, r, cuts, N, allow_multi=allow_multi, verbose=verbose)
        status, rounds, payload = enc.solve(max_rounds=max_rounds,
                                            time_budget=time_budget)
        dt = time.time() - t0
        print(f"  N={N:2d}: {status:8s} rounds={rounds:5d} lazy={len(enc.lazy):5d} "
              f"time={dt:6.1f}s")
        if status == 'SAT':
            D, mset = payload
            print(f"    ARCS: {sorted(D.arcs)}")
            res = verify_candidate(D, m, r, cuts)
            return ('SAT', N, D, res)
    return ('UNSAT/none', None, None, None)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "controls"

    if which in ("controls", "all"):
        # POSITIVE control: K33 (rook's graph), known tau=3 realizable at N=6.
        run_one("K33 rook", k33_family, range(6, 8), allow_multi=False,
                expect="SAT", time_budget=120)
        # negative controls (proven unrealizable at tau=3)
        run_one("K4 pattern", k4_family, range(4, 9), allow_multi=False,
                expect="UNSAT", time_budget=90)
        run_one("hub-W5", hub_w5_family, range(6, 11), allow_multi=False,
                expect="UNSAT", time_budget=90)

    if which == "pos":
        run_one("K33 rook", k33_family, range(6, 8), allow_multi=False,
                expect="SAT", time_budget=180)

    if which in ("c7", "all"):
        run_one("C-bar-7", cbar7_family, range(8, 17), allow_multi=False,
                expect="?", verbose=True, max_rounds=4000)

    if which == "c7multi":
        run_one("C-bar-7 (multi)", cbar7_family, range(8, 15), allow_multi=True,
                expect="?", verbose=True, max_rounds=4000)

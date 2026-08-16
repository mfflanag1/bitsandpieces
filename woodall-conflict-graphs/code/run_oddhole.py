"""Driver: validate the odd-hole encoder on even-hole positive controls
(C4, C6 -- both occur in the census, so MUST be SAT), then decide odd holes."""
import sys, time
from oddhole_exact import OddHoleEncoder, verify_oddhole


def run_one(m, Nrange, eager_tau=True, kmax=None, time_budget=120,
            verbose=False, max_rounds=5000, tag=""):
    print(f"\n=== C_{m}{('  '+tag) if tag else ''} "
          f"(eager_tau={eager_tau}, kmax={kmax}) ===", flush=True)
    for N in Nrange:
        t0 = time.time()
        enc = OddHoleEncoder(m, N, verbose=verbose)
        status, rounds, payload = enc.solve(eager_tau=eager_tau, kmax=kmax,
                                            max_rounds=max_rounds,
                                            time_budget=time_budget)
        dt = time.time() - t0
        print(f"  N={N:2d}: {status:8s} rounds={rounds:4d} "
              f"lazy={len(enc.lazy):5d} time={dt:7.1f}s", flush=True)
        if status == 'SAT':
            D, hole_idx, hole_uw, mset = payload
            print(f"    ARCS: {sorted(D.arcs)}")
            print(f"    HOLE ARCS e_0..e_{m-1}: {hole_uw}")
            res = verify_oddhole(D, m, hole_idx)
            return ('SAT', N, D, res)
    return ('UNSAT/none', None, None, None)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "validate"

    if which == "validate":
        # POSITIVE controls: even holes present in the census -> must be SAT.
        run_one(4, range(4, 8), time_budget=60)     # C4 everywhere in census
        run_one(6, range(6, 10), time_budget=180)   # C6 via L(K33) at N=6

    if which == "c5":
        run_one(5, range(5, 15), time_budget=300, verbose=True)

    if which == "c7":
        run_one(7, range(7, 16), time_budget=400, verbose=True)

    if which == "c9":
        run_one(9, range(9, 17), time_budget=400, verbose=True)

    if which == "odd":
        m = int(sys.argv[2])
        lo = int(sys.argv[3]) if len(sys.argv) > 3 else m
        hi = int(sys.argv[4]) if len(sys.argv) > 4 else m + 8
        tb = int(sys.argv[5]) if len(sys.argv) > 5 else 300
        run_one(m, range(lo, hi + 1), time_budget=tb, verbose=True)

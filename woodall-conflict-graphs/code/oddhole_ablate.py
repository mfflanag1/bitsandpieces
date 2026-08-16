"""Localization / ablation for the odd-hole obstruction.

Runs graded constraint subsets to isolate WHICH necessary condition is the
unsatisfiable one, mirroring the C-bar-7 ablation methodology.

Constraint layers (each necessary for an induced C_m at tau=3):
  BASE      : profiles + hole cross-vectors {i-1,i} + |delta^+(S_j)|=3.
  +TAU      : eager tau>=3 over all down-sets (cut structure, chords allowed).
  +TAUkmax  : tau>=3 only through |X|<=k or |X|>=N-k (degree localization).
  +INDUCED  : no size-3 dicut carries two non-adjacent hole arcs (CEGAR).
"""
import sys, time
from oddhole_exact import OddHoleEncoder, verify_oddhole


def structure_only(m, N, time_budget=60):
    """BASE + full eager tau, NO inducedness: is the cyclic size-3 cut
    structure realizable at tau=3 (chords allowed)?"""
    enc = OddHoleEncoder(m, N)
    st, rnds, pl = enc.solve(eager_tau=True, time_budget=time_budget,
                             check_induced=False)
    return st, pl


def structure_tau_kmax(m, N, kmax, time_budget=60):
    """BASE + tau enforced only via |X|<=kmax or |X|>=N-kmax, NO inducedness."""
    enc = OddHoleEncoder(m, N)
    st, rnds, pl = enc.solve(eager_tau=True, kmax=kmax, time_budget=time_budget,
                             check_induced=False)
    return st, pl


def full_induced(m, N, time_budget=120):
    """BASE + full tau + inducedness (genuine induced C_m decision)."""
    enc = OddHoleEncoder(m, N)
    st, rnds, pl = enc.solve(eager_tau=True, time_budget=time_budget,
                             check_induced=True)
    return st, rnds, pl


if __name__ == "__main__":
    mode = sys.argv[1]

    if mode == "structure":
        # find UNSAT->SAT boundary of the chorded cut structure per odd m
        for m in [5, 7, 9, 11, 13]:
            print(f"\n--- C_{m}: BASE+TAU (chords allowed) ---", flush=True)
            for N in range(m, m + 9):
                t0 = time.time()
                st, pl = structure_only(m, N, time_budget=90)
                print(f"  N={N:2d}: {st:8s}  ({time.time()-t0:.1f}s)", flush=True)
                if st == 'SAT':
                    D, hi, hu, ms = pl
                    print(f"        chorded realization found, arcs={sorted(D.arcs)}",
                          flush=True)
                    break
                if st == 'TIMEOUT':
                    break

    if mode == "kmax":
        # degree-localized tau (no inducedness): does the C-bar-7-style
        # source/sink degree obstruction appear for odd holes too?
        m = int(sys.argv[2])
        for N in range(m, m + 10):
            row = f"C_{m} N={N:2d}:"
            for k in [0, 1, 2]:
                t0 = time.time()
                st, pl = structure_tau_kmax(m, N, k, time_budget=60)
                row += f"  k<={k}:{st}({time.time()-t0:.0f}s)"
            print(row, flush=True)

    if mode == "degtau_induced":
        # BASE + tau via singletons/co-singletons only (kmax) + inducedness.
        # If UNSAT, the odd-hole obstruction reduces to END-DEGREE conditions
        # (like C-bar-7); if SAT, it genuinely needs interior tau (distinct).
        m = int(sys.argv[2])
        kmax = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        for N in range(m, m + 7):
            import time as _t
            t0 = _t.time()
            enc = OddHoleEncoder(m, N)
            st, rnds, pl = enc.solve(eager_tau=True, kmax=kmax,
                                     time_budget=150, check_induced=True)
            print(f"  C_{m} N={N:2d} (kmax={kmax}): {st:8s} rounds={rnds:4d} "
                  f"({_t.time()-t0:.1f}s)", flush=True)

    if mode == "induced":
        m = int(sys.argv[2])
        lo = int(sys.argv[3]) if len(sys.argv) > 3 else m
        hi = int(sys.argv[4]) if len(sys.argv) > 4 else m + 8
        tb = int(sys.argv[5]) if len(sys.argv) > 5 else 200
        print(f"--- C_{m}: FULL induced decision ---", flush=True)
        for N in range(lo, hi + 1):
            t0 = time.time()
            st, rnds, pl = full_induced(m, N, time_budget=tb)
            print(f"  N={N:2d}: {st:8s} rounds={rnds:4d} ({time.time()-t0:.1f}s)",
                  flush=True)
            if st == 'SAT':
                D, hi_, hu, ms = pl
                print(f"    ARCS={sorted(D.arcs)} HOLES={hu}", flush=True)
                verify_oddhole(D, m, hi_)
                break

"""Definitive single-solve (eager tau + eager inducedness) per-size decision.
Even holes (positive controls) must be SAT; odd holes are the question."""
import sys, time
from oddhole_exact import OddHoleEncoder, verify_oddhole


def run(m, Nrange, induced=True, verify=False):
    tag = "induced C_%d" % m if induced else "structure C_%d" % m
    print(f"=== {tag} (eager tau + eager inducedness={induced}) ===", flush=True)
    for N in Nrange:
        t0 = time.time()
        enc = OddHoleEncoder(m, N)
        st, pl = enc.solve_eager_full(induced=induced)
        dt = time.time() - t0
        nc = len(enc.clauses)
        print(f"  N={N:2d}: {st:6s}  clauses={nc:8d}  time={dt:7.1f}s", flush=True)
        if st == 'SAT' and verify:
            D, hi, hu = pl
            r = verify_oddhole(D, m, hi, verbose=False)
            print(f"      induced_C_m={r['induced_C_m']} tau={r['tau']} "
                  f"full_chrom_le3={r['full_chrom_le3']} arcs={sorted(D.arcs)}",
                  flush=True)
        if st == 'SAT' and not verify:
            print(f"      arcs={sorted(pl[0].arcs)} holes={pl[2]}", flush=True)


if __name__ == "__main__":
    m = int(sys.argv[1])
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else m
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else m + 8
    run(m, range(lo, hi + 1), induced=True, verify=(m % 2 == 0))

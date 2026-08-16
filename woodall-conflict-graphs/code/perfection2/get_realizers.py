"""Produce GENUINE tau=3 realizers of an induced C_m (even m) with the full
sound-and-complete encoder, and pickle them for the soundness machine-check."""
import pickle
import sys
import time

sys.path.insert(0, '..')
from oddhole_exact import OddHoleEncoder, verify_oddhole


def realizer(m, N):
    enc = OddHoleEncoder(m, N, symbreak=True)
    st, res = enc.solve_eager_full(kmax=None, induced=True)
    if st != 'SAT':
        return None
    D, hole_idx, hole_uw = res
    info = verify_oddhole(D, m, hole_idx, verbose=False)
    return {'m': m, 'N': N, 'arcs': list(D.arcs), 'hole_idx': hole_idx,
            'hole_uw': hole_uw, 'verify': info}


if __name__ == '__main__':
    out = {}
    for (m, N) in [(6, 6), (6, 7), (6, 8), (8, 8), (8, 9), (4, 4), (4, 5)]:
        t0 = time.time()
        try:
            r = realizer(m, N)
        except Exception as e:                # noqa: BLE001
            print(f"m={m} N={N}: ERROR {e}", flush=True)
            continue
        if r is None:
            print(f"m={m} N={N}: UNSAT", flush=True)
            continue
        v = r['verify']
        print(f"m={m} N={N}: SAT tau={v['tau']} inducedC{m}={v['induced_C_m']} "
              f"arcs={len(r['arcs'])} ({time.time()-t0:.0f}s)", flush=True)
        out[(m, N)] = r
    with open('realizers.pkl', 'wb') as f:
        pickle.dump(out, f)
    print("saved", len(out), "realizers")

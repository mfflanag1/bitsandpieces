"""Reproduce the singleton+cosingleton (kmax=1) scaling and analyze N=20 SAT."""
import sys, time
from c7_exact import ExactEncoder, cbar7_family
from verifier import min_dicut, all_dicuts, sources, dicut_arcs

m, r, cuts = cbar7_family()

def run(N, kmax=1):
    enc = ExactEncoder(m, r, cuts, N, allow_multi=False, symbreak=True)
    t0 = time.time()
    status, _, payload = enc.solve_eager_upto(kmax)
    dt = time.time() - t0
    return enc, status, payload, dt

if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    for N in range(lo, hi+1):
        enc, status, payload, dt = run(N)
        print(f"N={N:2d}: {status:5s} ({dt:.1f}s)", flush=True)
        if status == 'SAT':
            D, mset = payload
            tau, wit = min_dicut(D)
            print(f"   ARCS={sorted(D.arcs)}")
            print(f"   n={D.n} m={D.m}  TRUE min_dicut tau={tau}  witness|X|={len(wit) if wit else None} X={sorted(wit) if wit else None}")
            # profiles
            prof = {}
            for v in range(D.n):
                prof[v] = frozenset(j for j in range(r) if enc.p(v,j) in mset)
            for v in range(D.n):
                print(f"     v{v}: profile={sorted(prof[v])} |{len(prof[v])}|")
            # classify arcs
            def cv(u,w):
                return frozenset(prof[u]-prof[w])
            windows = {frozenset({s,(s+1)%7,(s+2)%7}): s for s in range(7)}
            for (u,w) in sorted(D.arcs):
                c = cv(u,w)
                lbl = 'AUX' if len(c)==0 else f'HOLE-W{windows.get(c,"??")}={sorted(c)}'
                print(f"     arc {u}->{w}: {lbl}")
            break

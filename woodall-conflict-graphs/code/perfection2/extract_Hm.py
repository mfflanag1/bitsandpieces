"""Extract the P_m configuration (blocks, tail profiles, H_m) realised by each
genuine even-hole realizer.  This is the ground truth for the parity analysis
and a positive control for pm_sat.py."""
import pickle
import sys

sys.path.insert(0, '..')
from check_schema import realizer_profiles
from pm_enum import Config


def config_of(r):
    m, N, arcs = r['m'], r['N'], r['arcs']
    hole_uw = r['hole_uw']
    prof = realizer_profiles(m, N, arcs, hole_uw)
    if prof is None:
        return None
    pm = [sum(1 << j for j in p) for p in prof]
    holelab = {hole_uw[i]: i for i in range(m)}
    out = []
    for (u, w) in arcs:
        cv = pm[u] & ~pm[w]
        if cv == 0:
            continue                      # auxiliary
        out.append((pm[u], pm[w], holelab.get((u, w))))
    return m, out, pm


def show(m, arcs):
    lab = lambda l: f"e{l}" if l is not None else "g "
    for (t, h, l) in sorted(arcs, key=lambda x: (x[2] is None, x[2], -x[0])):
        cv = t & ~h
        print(f"    {lab(l)}  cv={setstr(m,cv):<12} T={setstr(m,t):<14} "
              f"H={setstr(m,h)}")


def setstr(m, x):
    return '{' + ','.join(str(j) for j in range(m) if (x >> j) & 1) + '}'


if __name__ == '__main__':
    with open('realizers.pkl', 'rb') as f:
        R = pickle.load(f)
    for key in sorted(R):
        r = R[key]
        c = config_of(r)
        if c is None:
            print(f"C{r['m']} N={r['N']}: could not recover profiles")
            continue
        m, arcs, pm = c
        holes = [a for a in arcs if a[2] is not None]
        gs = [a for a in arcs if a[2] is None]
        blocks = sorted(t & ~h for (t, h, l) in gs)
        cfg = Config(m, arcs)
        ok, info = cfg.full_check()
        print(f"\n=== C{m}  N={r['N']}  ({len(arcs)} profile-changing arcs: "
              f"{len(holes)} hole + {len(gs)} g)  P_{m}-check={ok} {info}")
        print(f"    g-blocks: {[setstr(m,b) for b in blocks]}")
        show(m, arcs)
        print(f"    distinct profiles |R| = {len(cfg.profiles())}")

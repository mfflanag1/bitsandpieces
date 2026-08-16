"""Is the GHS core 3-coloring (rainbow on every size-3 dicut) DECOUPLED from
covering the large minimal dicuts, or COUPLED?

For each mixed tau=3 instance:
  - core arcs = arcs in some size-3 (minimum) dicut.
  - A 'core coloring' c0: assign each core arc a color in {0,1,2} so every
    size-3 dicut is rainbow (this is exactly a GHS transversal triple).
  - Extension: color the remaining (free) arcs so every LARGE (>=4) minimal
    dicut sees all 3 colors, WITHOUT recoloring core arcs.
Question: does a *fixed* core coloring always extend? If some proper core
coloring FAILS to extend (while 3 dijoins still exist via a different core
coloring), the GHS choice is COUPLED to the large dicuts -- that coupling is the
real obstruction of the open rho>=4 region.
"""
import sys, random, itertools
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1]) + '/general')
from gen import Digraph, random_dag, analyze, minimal_dicuts, pack3_all
from verifier import all_dicuts
from pysat.solvers import Glucose3
from pysat.formula import IDPool


def core_and_large(D):
    md = minimal_dicuts(D)
    s3 = [c for c in md if len(c) == 3]
    large = [c for c in md if len(c) > 3]
    core = set().union(*s3) if s3 else set()
    return s3, large, core


def sample_core_coloring(D, s3, core, rng, forbid=None):
    """Return a dict arc->color, rainbow on every size-3 dicut, or None.
    `forbid` is a list of previous colorings to exclude (blocking clauses)."""
    pool = IDPool(); var = lambda a, c: pool.id((a, c))
    s = Glucose3()
    core = sorted(core)
    for a in core:
        s.add_clause([var(a, 0), var(a, 1), var(a, 2)])
        for c1, c2 in itertools.combinations(range(3), 2):
            s.add_clause([-var(a, c1), -var(a, c2)])
    for C in s3:  # rainbow: all three arcs distinct colors
        arcs = list(C)
        for x, y in itertools.combinations(arcs, 2):
            for c in range(3):
                s.add_clause([-var(x, c), -var(y, c)])
    for col in (forbid or []):
        s.add_clause([-var(a, col[a]) for a in core])
    # random polarity to diversify solutions
    if not s.solve():
        s.delete(); return None
    model = set(l for l in s.get_model() if l > 0)
    s.delete()
    out = {}
    for a in core:
        for c in range(3):
            if var(a, c) in model:
                out[a] = c
    return out


def extends(D, large, core, c0):
    """Given fixed core coloring c0, can free arcs be colored so every large
    minimal dicut is colorful?"""
    if not large:
        return True
    pool = IDPool(); var = lambda a, c: pool.id((a, c))
    s = Glucose3()
    free = [a for a in range(D.m) if a not in core]
    for a in free:
        s.add_clause([var(a, 0), var(a, 1), var(a, 2)])
        for c1, c2 in itertools.combinations(range(3), 2):
            s.add_clause([-var(a, c1), -var(a, c2)])
    for C in large:
        core_cols = {c0[a] for a in C if a in core}
        for c in range(3):
            if c in core_cols:
                continue  # already present from a core arc
            lits = [var(a, c) for a in C if a not in core]
            if not lits:
                s.delete(); return False  # color c impossible in C
            s.add_clause(lits)
    ok = s.solve(); s.delete()
    return bool(ok)


def run(trials, seed=11, samples_per=6):
    rng = random.Random(seed)
    inst = coupled = decoupled_all = 0
    for _ in range(trials):
        n = rng.randint(6, 11)
        D = random_dag(n, rng.uniform(0.3, 0.72), rng)
        info = analyze(D)
        if info is None or info['tau'] != 3 or info['pure']:
            continue
        s3, large, core = core_and_large(D)
        if not large:
            continue
        inst += 1
        # sample several distinct core colorings; does each extend?
        seen = []
        any_fail = False; all_ok = True
        for _ in range(samples_per):
            c0 = sample_core_coloring(D, s3, core, rng, forbid=seen)
            if c0 is None:
                break
            seen.append(c0)
            if not extends(D, large, core, c0):
                any_fail = True; all_ok = False
        if any_fail:
            coupled += 1
            if coupled <= 2:
                print(f"  COUPLED example n={n} m={D.m} large-sizes="
                      f"{sorted(len(c) for c in large)} arcs={D.arcs}")
        if all_ok:
            decoupled_all += 1
    print(f"[couple] mixed instances with large dicuts={inst}")
    print(f"  some sampled core-coloring FAILS to extend (coupling): {coupled}")
    print(f"  all sampled core-colorings extend (decoupled): {decoupled_all}")
    print("  (both can hold if only some samples fail; 3 dijoins still exist in all)")


if __name__ == "__main__":
    import time; t = time.time()
    run(4000)
    print(f"  ({time.time()-t:.1f}s)")

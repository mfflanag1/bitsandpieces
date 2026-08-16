"""Independent machine-check of the coupling witness.
n=9, m=17 multigraph, tau=3, 3 dijoins exist, but not every proper GHS core
3-coloring (rainbow on every size-3 minimum dicut) extends to make the large
minimal dicuts polychromatic."""
import itertools
import sys, os
# locate the project root by marker subdirs (robust to renaming the tree),
# stopping at the filesystem root so a missing marker cannot loop forever.
_WROOT = os.path.dirname(os.path.abspath(__file__))
while _WROOT != os.path.dirname(_WROOT) and not (
        os.path.isdir(os.path.join(_WROOT, 'general')) and
        os.path.isdir(os.path.join(_WROOT, 'breakthrough'))):
    _WROOT = os.path.dirname(_WROOT)
sys.path.insert(0, _WROOT)
from verifier import Digraph, all_dicuts, min_dicut, pack_exists
from tau3_theory import minimal_dicuts

arcs = [(0,1),(0,2),(0,3),(1,3),(1,3),(1,4),(1,4),(1,7),(1,7),
        (2,5),(2,8),(3,8),(4,6),(4,6),(5,6),(5,7),(5,8)]
D = Digraph(9, arcs)
tau, _ = min_dicut(D)
dcuts = all_dicuts(D)
md = minimal_dicuts(D, dcuts)
s3 = [c for c in md if len(c) == 3]
large = [c for c in md if len(c) > 3]
core = sorted(set().union(*s3)) if s3 else []
free = [a for a in range(D.m) if a not in set(core)]

print(f"n={D.n} m={D.m} tau={tau}")
print(f"minimal dicuts: {len(md)} (size-3: {len(s3)}, size>=4: {len(large)})")
print(f"large-dicut sizes: {sorted(len(c) for c in large)}")
print(f"core arcs: {len(core)}  free arcs: {len(free)}")
print(f"3 disjoint dijoins exist (pack3)? {pack_exists(D, 3, dcuts)}")

# enumerate ALL proper core colorings: rainbow on every size-3 dicut
# brute force over 3^|core| assignments, filter rainbow-on-s3
def rainbow(coloring, C):
    return len({coloring[a] for a in C}) == 3

all_core = []
for assign in itertools.product(range(3), repeat=len(core)):
    coloring = dict(zip(core, assign))
    if all(rainbow(coloring, C) for C in s3):
        all_core.append(coloring)

def extends(c0):
    # can we color free arcs so every large dicut is polychromatic (all 3 colors)?
    # SAT-free: greedy is not enough; do a small CSP via backtracking over free arcs
    # restricted to those in large dicuts.
    relevant = sorted({a for C in large for a in C if a in set(free)})
    # requirement per large dicut: colors present must cover {0,1,2}
    core_set = set(core)
    need = []
    for C in large:
        present = {c0[a] for a in C if a in core_set}
        missing = set(range(3)) - present
        freearcs = [a for a in C if a not in core_set]
        need.append((missing, freearcs))
    # backtracking assignment of relevant free arcs
    idx = {a: i for i, a in enumerate(relevant)}
    assign = [None] * len(relevant)
    # order dicut constraints; use simple DFS over free arcs with forward check
    def feasible():
        # check each dicut can still be satisfied given partial assignment
        for missing, freearcs in need:
            got = set()
            unassigned = 0
            for a in freearcs:
                v = assign[idx[a]]
                if v is None:
                    unassigned += 1
                else:
                    got.add(v)
            if not (missing <= got) and unassigned == 0:
                return False
        return True
    def bt(i):
        if i == len(relevant):
            return all(missing <= {assign[idx[a]] for a in freearcs}
                       for missing, freearcs in need)
        for c in range(3):
            assign[i] = c
            if feasible() and bt(i + 1):
                return True
        assign[i] = None
        return False
    return bt(0)

ext = sum(1 for c0 in all_core if extends(c0))
fail = len(all_core) - ext
print(f"\nproper core colorings (raw, incl. color perms): {len(all_core)}")
print(f"  extend to polychromatic large dicuts: {ext}")
print(f"  FAIL to extend: {fail}")

# up to color permutation (S_3): representative count
def canon(c0):
    # relabel colors by first-appearance order along sorted core
    remap = {}; nxt = 0; out = []
    for a in core:
        v = c0[a]
        if v not in remap:
            remap[v] = nxt; nxt += 1
        out.append(remap[v])
    return tuple(out)
classes = {}
for c0 in all_core:
    classes.setdefault(canon(c0), c0)
ext_c = sum(1 for rep in classes.values() if extends(rep))
print(f"\nup to color permutation: {len(classes)} classes, "
      f"{ext_c} extend, {len(classes)-ext_c} fail")

"""Catalog of realizable M1(D,1) for sink-regular (3,4)-bipartite rho=4 digraphs,
using the CORRECTED build (m1build_fixed) and CORRECT tau filtering (compute_tau).

Pipeline:
  generate valid digraphs -> keep tau EXACTLY 3 -> build M1 -> keep rank-4-on-12
  -> dedup up to matroid isomorphism -> compute invariants -> mine.
"""
import sys, os, itertools, random
from collections import Counter, defaultdict
# locate the project root by marker subdirs (robust to renaming the tree),
# stopping at the filesystem root so a missing marker cannot loop forever.
_WROOT = os.path.dirname(os.path.abspath(__file__))
while _WROOT != os.path.dirname(_WROOT) and not (
        os.path.isdir(os.path.join(_WROOT, 'general')) and
        os.path.isdir(os.path.join(_WROOT, 'breakthrough'))):
    _WROOT = os.path.dirname(_WROOT)
sys.path.insert(0, os.path.join(_WROOT, 'general'))
sys.path.insert(0, os.path.join(_WROOT, 'general', 'rank4'))
sys.path.insert(0, os.path.join(_WROOT, 'breakthrough'))

from matroid import Matroid, is_sbo
from m1build_fixed import build_M1
from repr_matroid import three_partitions, lemma_holds
from structured import has_MK4_minor as _has_MK4_minor_ref, iso_to_MK4
from verify_step0 import compute_tau


def _quick_is_mk4(four_masks):
    """Do 4 triple-bitmasks (the dependent triples of a rank-3 6-element matroid)
    form M(K4)?  M(K4)'s 4 three-point lines = K4's triangles: union = 6 elements,
    each element on exactly 2 lines, each pair of lines meets in exactly 1 element.
    (Validated against iso_to_MK4.)"""
    union = 0
    for m in four_masks:
        union |= m
    if bin(union).count('1') != 6:
        return False
    # each element on exactly 2 of the 4 triples
    for b in range(union.bit_length()):
        if union & (1 << b):
            c = sum(1 for m in four_masks if m & (1 << b))
            if c != 2:
                return False
    # each pair of triples shares exactly 1 element
    for a, b in itertools.combinations(four_masks, 2):
        if bin(a & b).count('1') != 1:
            return False
    return True


def _mk4_from_dep_triples(dep_masks, elem_list):
    """Given the DEPENDENT-triple bitmasks of a rank-3 matroid on elem_list, is some
    6-element restriction ~= M(K4)?  M(K4) has exactly 4 dependent triples out of 20.
    Iterate the (fixed) 6-subsets, count dependent triples via bitmask; a candidate
    (count==4) is confirmed by the M(K4) incidence test.  Bounded regardless of |dep|."""
    if len(dep_masks) < 4:
        return False
    dep = list(dep_masks)
    for six in itertools.combinations(elem_list, 6):
        sm = 0
        for x in six: sm |= (1 << x)
        depin = []
        for m in dep:
            if m & sm == m:
                depin.append(m)
                if len(depin) > 4:
                    break
        if len(depin) == 4 and _quick_is_mk4(depin):
            return True
    return False


def has_MK4_minor(M):
    """FAST complete M(K4)-minor test for rank<=4 -> M(K4) (rank3, 6 elts).
    Counts the few DEPENDENT triples (3-circuits) rather than the many independent
    ones.  A rank-3 6-element restriction ~= M(K4) has exactly 4 dependent triples
    (K4's triangles) spanning all 6 elements."""
    ground = sorted(M.ground)
    # ---- C = empty: rank-3 restriction of M.  Dependent triples of M = 3-circuits
    #      (triples with rank <= 2).  A triple is dependent iff it lies in NO basis.
    in_basis = set()
    for b in M.bases:
        for t in itertools.combinations(sorted(b), 3):
            in_basis.add(t)
    dep0 = []
    for t in itertools.combinations(ground, 3):
        if t not in in_basis:
            tm = 0
            for x in t: tm |= (1 << x)
            dep0.append(tm)
    if _mk4_from_dep_triples(dep0, ground):
        return True
    # ---- C = {e}: contract one non-loop.  Dependent triples of M/e = { t : t u {e}
    #      is a NON-basis of M }  (t a 3-subset of ground\{e}).
    if M.r >= 4:
        bset = M.bases
        for e in ground:
            if not any(e in b for b in M.bases):
                continue  # loop
            rem = [x for x in ground if x != e]
            dep = []
            for t in itertools.combinations(rem, 3):
                if frozenset((*t, e)) not in bset:
                    tm = 0
                    for x in t: tm |= (1 << x)
                    dep.append(tm)
            if _mk4_from_dep_triples(dep, rem):
                return True
    return False


def _has_MK4_minor_slow(M):
    """Kept for reference/testing (the earlier implementation).
    Same coverage as structured.has_MK4_minor (proven complete: rank-4->3 minors
    contract exactly one non-loop C (|C|=1, rank drops 1) or none (|C|=0); |C|=2
    would drop rank to <=2).  Contracting a rank-1 parallel class = contract one +
    delete rest, subsumed by scanning 6-subsets of M/e.)  We avoid restrict()/indep()
    by working directly with the independent-triple family of each rank-3 minor."""
    def scan_triples(indep3, elems):
        # indep3: set of frozenset triples that are independent in the rank-3 matroid
        # on `elems`.  Return True if some 6-subset restricts to M(K4).
        for six in itertools.combinations(elems, 6):
            sixset = set(six)
            trs = [t for t in indep3 if t <= sixset]
            if len(trs) == 16:   # M(K4): 16 of 20 triples independent
                R = Matroid(sorted(six), trs)
                if iso_to_MK4(R):
                    return True
        return False

    # C = empty: rank-3 restriction of M.  indep triples of M:
    indep3_M = set()
    for b in M.bases:
        bl = tuple(b)
        for t in itertools.combinations(bl, 3):
            indep3_M.add(frozenset(t))
    # a 6-subset restricts to rank 3 iff it contains NO basis; scan_triples on those
    ground = list(M.ground)
    for six in itertools.combinations(ground, 6):
        sixset = set(six)
        if M.r >= 4 and any(b <= sixset for b in M.bases):
            continue  # rank-4 restriction (only 4-element bases raise rank>3)
        trs = [t for t in indep3_M if t <= sixset]
        if len(trs) == 16 and iso_to_MK4(Matroid(sorted(six), trs)):
            return True
    if M.r >= 4:
        for e in ground:
            if not any(e in b for b in M.bases):
                continue  # loop
            # independent triples of M/e = {b\e : e in b}
            con = set(frozenset(b - {e}) for b in M.bases if e in b)
            rem = [x for x in ground if x != e]
            if scan_triples(con, rem):
                return True
    return False

# ----------------------------------------------------------------------------
# Digraph generators.  A digraph <=> a list of sinks, each a 3-subset of sources.
# Sources 0..11 must have degree 4 (active); sources 12..11+s3 degree 3 (inactive).
# ----------------------------------------------------------------------------

def sinks_to_arcs(nsrc, sinks):
    arcs = []
    sid = nsrc
    for nb in sinks:
        for u in nb:
            arcs.append((u, sid))
        sid += 1
    return nsrc, arcs


def gen_degree_seq(s3, seed, core_sizes=(4, 5, 6, 7, 8, 12), overlap_bias=0.65):
    """Random valid sink-list with degree seq (12 x deg4, s3 x deg3), biased to
    reuse 3-subsets drawn from a random 'core' of active sources (forces overlap)."""
    rng = random.Random(seed)
    nsrc = 12 + s3
    deg_target = {u: (4 if u < 12 else 3) for u in range(nsrc)}
    t = 16 + s3
    cs = rng.choice(core_sizes)
    core = rng.sample(range(12), min(cs, 12))
    fav = [tuple(sorted(c)) for c in itertools.combinations(core, 3)]
    for _ in range(400):
        deg = {u: 0 for u in range(nsrc)}
        sinks = []
        ok = True
        for _s in range(t):
            picked = None
            for _try in range(300):
                if fav and rng.random() < overlap_bias:
                    nb = rng.choice(fav)
                else:
                    nb = tuple(sorted(rng.sample(range(nsrc), 3)))
                if all(deg[u] < deg_target[u] for u in nb):
                    picked = nb
                    break
            if picked is None:
                ok = False
                break
            for u in picked:
                deg[u] += 1
            sinks.append(picked)
        if ok and all(deg[u] == deg_target[u] for u in range(nsrc)):
            return sinks_to_arcs(nsrc, sinks)
    return None


# ----------------------------------------------------------------------------
# Matroid isomorphism (WL colour refinement to prune, exact base-family check).
# ----------------------------------------------------------------------------

def wl_colours(M, rounds=4):
    els = list(M.ground)
    bases = [tuple(sorted(b)) for b in M.bases]
    bydeg = {e: sum(1 for b in M.bases if e in b) for e in els}
    col = {e: bydeg[e] for e in els}
    for _ in range(rounds):
        newsig = {}
        for e in els:
            sigs = []
            for b in bases:
                if e in b:
                    sigs.append(tuple(sorted(col[f] for f in b if f != e)))
            newsig[e] = (col[e], tuple(sorted(sigs)))
        # compress
        order = sorted(set(newsig.values()))
        cmap = {v: i for i, v in enumerate(order)}
        newcol = {e: cmap[newsig[e]] for e in els}
        if newcol == col:
            break
        col = newcol
    return col


def canon_key(M):
    """Cheap isomorphism-invariant key (may collide; iso() disambiguates).
    Avoids the O(2^n) circuit enumeration used in the full invariant record."""
    col = wl_colours(M)
    colhist = tuple(sorted(Counter(col.values()).values()))
    # per-colour base-degree multiset is already folded into WL; add a 2nd cheap
    # invariant: distribution of pair co-basis counts.
    return (M.r, len(M.ground), len(M.bases), colhist)


def fingerprint(M):
    """FAST iso-invariant fingerprint (no backtracking).  Iso matroids share it.
    Distinct fingerprints => non-isomorphic (guaranteed).  Equal fingerprint =>
    isomorphic in practice for this family (collisions are checked post-hoc by
    comparing full invariant records within a bucket).  Combines stable WL colours
    with the colour-tuple profiles of bases and of non-bases."""
    col = wl_colours(M, rounds=6)
    colhist = tuple(sorted(Counter(col.values()).values()))
    base_tuples = Counter(tuple(sorted(col[x] for x in b)) for b in M.bases)
    ground = list(M.ground)
    nonbase_tuples = Counter()
    bset = M.bases
    for c in itertools.combinations(ground, 4):
        if frozenset(c) not in bset:
            nonbase_tuples[tuple(sorted(col[x] for x in c))] += 1
    return (M.r, len(M.ground), len(M.bases), colhist,
            tuple(sorted(base_tuples.items())),
            tuple(sorted(nonbase_tuples.items())),
            circuit_sizes(M))


# ---- Canonical form via individualization-refinement (correct iso key) -------

def _refine(bases_by_el, els, colouring):
    """Colour refinement to a stable, label-independent colouring (dict el->int)."""
    col = dict(colouring)
    while True:
        sig = {}
        for e in els:
            lst = []
            for b in bases_by_el[e]:
                lst.append(tuple(sorted(col[f] for f in b if f != e)))
            sig[e] = (col[e], tuple(sorted(lst)))
        order = sorted(set(sig.values()))
        cmap = {v: i for i, v in enumerate(order)}
        newcol = {e: cmap[sig[e]] for e in els}
        if newcol == col:
            return col
        col = newcol


def canonical_form(M, budget=40000):
    """Return (canon_bases_tuple, complete_bool).  Two matroids are isomorphic iff
    their complete canonical forms are equal.  Uses individualization-refinement;
    if the node budget is exceeded, returns (best_so_far, False) -- callers then
    treat it as a strong invariant that may OVER-split (never falsely merge)."""
    els = sorted(M.ground)
    bases_by_el = {e: [b for b in M.bases if e in b] for e in els}
    baseset = M.bases
    nodes = [0]
    best = [None]
    complete = [True]

    def emit(col):
        # col discrete: bijection el->0..n-1
        lab = col
        canon = tuple(sorted(tuple(sorted(lab[x] for x in b)) for b in baseset))
        if best[0] is None or canon < best[0]:
            best[0] = canon

    def rec(col):
        nodes[0] += 1
        if nodes[0] > budget:
            complete[0] = False
            return
        # cells
        cells = defaultdict(list)
        for e, c in col.items():
            cells[c].append(e)
        if all(len(v) == 1 for v in cells.values()):
            emit(col)
            return
        # target: smallest cell of size>1 (ties: smallest colour)
        target = min((c for c, v in cells.items() if len(v) > 1),
                     key=lambda c: (len(cells[c]), c))
        for v in cells[target]:
            # individualize v: give it a fresh smaller colour, shift others up
            newcol = {e: (col[e] + 1) for e in els}
            newcol[v] = 0
            # re-normalize then refine
            ref = _refine(bases_by_el, els, newcol)
            rec(ref)
            if not complete[0] and nodes[0] > budget:
                return

    start = _refine(bases_by_el, els, {e: 0 for e in els})
    rec(start)
    return best[0], complete[0]


def circuit_sizes(M):
    ground = list(M.ground)
    indep = M.indep()
    sizes = Counter()
    for k in range(1, len(ground) + 1):
        for C in itertools.combinations(ground, k):
            Cs = frozenset(C)
            if Cs in indep:
                continue
            if all(frozenset(C[:i] + C[i+1:]) in indep for i in range(len(C))):
                sizes[k] += 1
    return tuple(sorted(sizes.items()))


def iso(M, N):
    if len(M.ground) != len(N.ground) or M.r != N.r or len(M.bases) != len(N.bases):
        return False
    cM, cN = wl_colours(M), wl_colours(N)
    # colour-class multisets must match
    from collections import Counter as C
    clsM = defaultdict(list); clsN = defaultdict(list)
    for e, c in cM.items(): clsM[c].append(e)
    for e, c in cN.items(): clsN[c].append(e)
    sigM = sorted((len(v),) for v in clsM.values())
    sigN = sorted((len(v),) for v in clsN.values())
    if sigM != sigN:
        return False
    # map colour classes of M to classes of N of equal size & count; then backtrack
    Nbases = N.bases
    Mground = list(M.ground)
    # build target-colour -> source-colour compatibility by class size
    # (colours are opaque ints; match by size then verify)
    Mcls = {c: v for c, v in clsM.items()}
    Ncls = {c: v for c, v in clsN.items()}
    # group classes by size
    NbySize = defaultdict(list)
    for c, v in Ncls.items():
        NbySize[len(v)].append(c)
    # order M elements by class size (smallest first) for pruning
    order = sorted(Mground, key=lambda e: (len(Mcls[cM[e]]), cM[e]))
    # candidate targets for each M element: elements in an N class of same size as e's class
    # We do full backtracking assigning images, respecting colour-class structure loosely:
    # require |Mcls[cM[e]]| == |Ncls[cN[img]]| and injectivity, then final base check.
    Ntargets_by_size = defaultdict(list)
    for e in N.ground:
        Ntargets_by_size[len(Ncls[cN[e]])].append(e)

    assign = {}
    used = set()
    Mbaseset = M.bases

    def compatible(e, img):
        # all fully-assigned bases through e mapped correctly (partial check)
        for b in Mbaseset:
            if e in b and all((f == e or f in assign) for f in b):
                mapped = frozenset(assign[f] if f != e else img for f in b)
                if mapped not in Nbases:
                    return False
        # also: any fully assigned NON-basis 4-set through e must map to non-basis
        return True

    def bt(i):
        if i == len(order):
            # verify full base family
            mapped = frozenset(frozenset(assign[x] for x in b) for b in M.bases)
            return mapped == Nbases
        e = order[i]
        sz = len(Mcls[cM[e]])
        for img in Ntargets_by_size[sz]:
            if img in used:
                continue
            assign[e] = img
            if compatible(e, img):
                used.add(img)
                if bt(i + 1):
                    return True
                used.discard(img)
            del assign[e]
        return False

    return bt(0)


# ----------------------------------------------------------------------------
# Representability over GF(q).
# ----------------------------------------------------------------------------

def _gf4_tables():
    # GF(4)={0,1,2,3}, 2=a,3=a+1, a^2=a+1=3.  Build add/mul.
    add = [[i ^ j for j in range(4)] for i in range(4)]  # GF(4) add = XOR on 2 bits
    mul = [[0]*4 for _ in range(4)]
    # represent elements as poly over GF(2): 0=00,1=01,a=10,a+1=11 ; but we use 0,1,2,3
    # map int->bits: 0->(0,0),1->(0,1)?  Use: value v in {0..3} bits (v>>1,v&1) = (c1,c0) => c1*a + c0
    def to(v): return (v >> 1, v & 1)
    def frm(c1, c0): return (c1 << 1) | c0
    for i in range(4):
        for j in range(4):
            a1, a0 = to(i); b1, b0 = to(j)
            # (a1 a + a0)(b1 a + b0) = a1 b1 a^2 + (a1 b0 + a0 b1) a + a0 b0
            # a^2 = a + 1
            hi = a1 & b1  # coeff of a^2
            c1 = (a1 & b0) ^ (a0 & b1) ^ hi   # a-coeff plus hi (from a^2=a)
            c0 = (a0 & b0) ^ hi               # const plus hi (from a^2=1)
            mul[i][j] = frm(c1, c0)
    return add, mul

_GF4_ADD, _GF4_MUL = _gf4_tables()


class GFq:
    def __init__(self, q):
        self.q = q
        self.gf4 = (q == 4)
    def add(self, a, b):
        return _GF4_ADD[a][b] if self.gf4 else (a + b) % self.q
    def sub(self, a, b):
        return _GF4_ADD[a][b] if self.gf4 else (a - b) % self.q  # char2 sub=add
    def mul(self, a, b):
        return _GF4_MUL[a][b] if self.gf4 else (a * b) % self.q
    def inv(self, a):
        if self.gf4:
            for x in range(1, 4):
                if _GF4_MUL[a][x] == 1:
                    return x
            raise ZeroDivisionError
        return pow(a, self.q - 2, self.q)
    def elements(self):
        return range(self.q)
    def nonzero_vecs(self, dim):
        for v in itertools.product(range(self.q), repeat=dim):
            if any(v):
                yield v


def indep4(F, vs):
    """Are 4 length-4 vectors independent over field F? (rank==4 via elimination)."""
    rows = [list(v) for v in vs]
    n = len(rows); m = 4
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if rows[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        invp = F.inv(rows[r][c])
        rows[r] = [F.mul(x, invp) for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [F.sub(rows[i][k], F.mul(f, rows[r][k])) for k in range(m)]
        r += 1
    return r == 4


def representable(M, q, node_budget=400000):
    """Backtracking search for a GF(q) representation of rank-4 matroid M on n elts.
    Fix a reference basis to identity (columns e0..e3) using change of basis.
    Returns True / False / None(budget exceeded)."""
    F = GFq(q)
    els = list(M.ground)
    n = len(els)
    B0 = tuple(sorted(next(iter(M.bases))))
    idx = {e: i for i, e in enumerate(els)}
    # identity assignment for B0
    ident = {}
    for k, e in enumerate(B0):
        v = [0, 0, 0, 0]; v[k] = 1
        ident[e] = tuple(v)
    rest = [e for e in els if e not in ident]
    # order rest to maximise early full-4-subset constraints: greedily by overlap
    placed = set(B0)
    order = []
    remaining = set(rest)
    while remaining:
        # pick element in most bases with 3 already-placed partners
        best = None; bestcnt = -1
        for e in remaining:
            cnt = 0
            for b in M.bases:
                if e in b and len(b & placed) == 3:
                    cnt += 1
            if cnt > bestcnt:
                bestcnt = cnt; best = e
        order.append(best); placed.add(best); remaining.discard(best)

    assign = dict(ident)
    vecs = list(F.nonzero_vecs(4))
    counter = [0]
    basefs = M.bases

    def ok_with(e, v):
        assign[e] = v
        for b in M.bases:
            if e in b and all(f in assign for f in b):
                sub = [assign[f] for f in b]
                if indep4(F, sub) != (b in basefs):
                    return False
        # non-basis 4-subsets through e fully assigned:
        for c in itertools.combinations([f for f in assign if f != e], 3):
            s = frozenset(c) | {e}
            if len(s) == 4:
                sub = [assign[f] for f in s]
                if indep4(F, sub) != (s in basefs):
                    return False
        return True

    def bt(i):
        if counter[0] > node_budget:
            return None
        if i == len(order):
            return True
        e = order[i]
        for v in vecs:
            counter[0] += 1
            if counter[0] > node_budget:
                return None
            assign[e] = v
            if ok_with(e, v):
                r = bt(i + 1)
                if r is True:
                    return True
                if r is None:
                    return None
            assign.pop(e, None)
        return False

    return bt(0)


def binary_via_no_U24(M):
    """M is GF(2)-representable iff it has no U(2,4) minor (Tutte). Independent
    cross-check for q=2.  U(2,4) minor: contract independent C (rank drops to 2),
    then a 4-element restriction that is U(2,4) (rank2, all 2-subsets independent)."""
    from structured import contract
    def has_U24(N):
        for four in itertools.combinations(N.ground, 4):
            R = N.restrict(four)
            if R.r == 2 and len(R.bases) == 6:
                return True
        return False
    # contract independent sets of size r-2 = 2 (rank4) or 1 (rank3) or 0
    ground = list(M.ground)
    for k in range(0, M.r - 1):  # contract k elements, need result rank>=2
        for C in itertools.combinations(ground, k):
            Cs = frozenset(C)
            if M.rank(Cs) != k:
                continue  # not independent
            N = M
            ok = True
            for e in C:
                if not any(e in b for b in N.bases):
                    ok = False; break
                N = contract(N, e)
            if not ok:
                continue
            if N.r >= 2 and has_U24(N):
                return False  # has U(2,4) minor -> NOT binary
    return True  # no U(2,4) minor -> binary


# ----------------------------------------------------------------------------
# Connectivity: M connected iff every two elements lie in a common circuit.
# ----------------------------------------------------------------------------

def is_connected(M):
    ground = list(M.ground)
    if len(ground) <= 1:
        return True
    indep = M.indep()
    # union-find over elements joined by a common circuit
    parent = {e: e for e in ground}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def union(a, b):
        parent[find(a)] = find(b)
    for k in range(1, len(ground) + 1):
        for C in itertools.combinations(ground, k):
            Cs = frozenset(C)
            if Cs in indep:
                continue
            if all(frozenset(C[:i] + C[i+1:]) in indep for i in range(len(C))):
                # circuit: union all its elements
                for x in C[1:]:
                    union(C[0], x)
    roots = {find(e) for e in ground}
    return len(roots) == 1


# ----------------------------------------------------------------------------
# Full invariant record for one matroid.
# ----------------------------------------------------------------------------

def invariants(M):
    rec = {}
    rec['nbases'] = len(M.bases)
    rec['uniform'] = (rec['nbases'] == 495)
    rec['sbo'] = is_sbo(M)
    hold, npart = lemma_holds(M, {})
    rec['dodge'] = hold
    rec['npart'] = npart
    rec['connected'] = is_connected(M)
    rec['mk4_minor'] = has_MK4_minor(M)
    rec['circuits'] = circuit_sizes(M)
    # representability.  GF(2) is settled exactly by the no-U(2,4)-minor test.
    rep = {}
    rec['binary_noU24'] = binary_via_no_U24(M)
    rep[2] = rec['binary_noU24']   # Tutte: binary <=> no U(2,4) minor (exact)
    budgets = {3: 300000, 4: 150000, 5: 90000}
    for q in (3, 4, 5):
        rep[q] = representable(M, q, node_budget=budgets[q])
    rec['repr'] = rep     # True / False / None(=inconclusive within budget)
    return rec

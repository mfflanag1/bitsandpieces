"""
EXACT (sound AND complete up to N vertices) DAG-synthesis decision for:
    "does a tau=3 DAG have a size-3 min-cut conflict graph containing an
     induced cycle C_m?"

Companion / analogue of c7_exact.py (the C-bar-7 antihole encoder).  The odd
hole is the LAST residual obstruction to perfection of the tau=3 conflict graph
(PERFECTION_REPORT sec 3.4, 7.3; C7_CONSTRUCTION_REPORT).

------------------------------------------------------------------------------
WHY A NEW ENCODER (not just c7_exact with a new family)
------------------------------------------------------------------------------
c7_exact forces every arc's cross-vector to be EITHER empty OR one of a FIXED
list of incidence vectors, each realized exactly once.  That is COMPLETE for
C-bar-7 only because the antihole is dense: every third arc of every triangle is
itself a hole arc, so the whole incidence is pinned.  An odd HOLE is sparse:
each conflict triangle C_j = {e_j, e_{j+1}, g_j} has a THIRD arc g_j that is
NOT a hole vertex (in an induced C_m, m>=5, two adjacent hole arcs have no common
neighbour, so g_j cannot be any hole arc -- proven inline below) and whose
incidence to the m designated cuts is FREE (the g_j may even be shared across
cuts).  Hard-coding g_j = singleton would only be a RESTRICTION, so its UNSAT
would be a false no-go.  Here we keep the g's free: we fix ONLY the hole arcs'
cross-vectors (the proven Arc-Separation Lemma, PERFECTION_REPORT sec 3.3) and
enforce |delta^+(S_j)| = 3 exactly.  Completeness is preserved.

------------------------------------------------------------------------------
THE MODEL (profile reformulation, as in c7_exact)
------------------------------------------------------------------------------
An induced C_m in the conflict graph of a tau=3 DAG D means: m distinct arcs
e_0..e_{m-1}, and m size-3 down-sets T_0..T_{m-1} (choose one witness per cyclic
edge) with
        delta^+(T_j) = { e_j, e_{j+1 mod m}, g_j }  (|.| = 3),
such that the conflict subgraph induced on {e_0..e_{m-1}} is EXACTLY the cycle
(no e_i, e_k with k not in {i-1,i+1} share any size-3 dicut).

Profiles: pi(v) = { j : v in T_j } subseteq Z_m.  Put S_j := {v : j in pi(v)}.
For every arc (u,w) require pi(w) subseteq pi(u)  (each S_j is a down-set).  Arc
(u,w) lies in delta^+(S_j) iff j in pi(u)\pi(w) =: cross-vector cv(u,w).

  * ARC-SEPARATION LEMMA (proven, sec 3.3): hole arc e_i lies in delta^+(T_j)
    iff j in {i-1, i} (mod m).  So we FIX cv(e_i) = {(i-1)%m, i}.
  * CUT-EXACTNESS: for each j, EXACTLY 3 arcs cross S_j.  e_j and e_{j+1} always
    cross S_j (forced by their cv), and no OTHER hole arc does (e_k crosses S_j
    iff j in {k-1,k} iff k in {j,j+1}); so the third crosser is automatically a
    non-hole arc, with completely free identity/incidence.  This is the flexible
    part that keeps the search complete.
  * tau = 3: every nontrivial down-set X has |delta^+(X)| >= 3 (eager over all X,
    or lazy CEGAR).
  * INDUCEDNESS: no size-3 dicut delta^+(X) contains two hole arcs e_i,e_k with
    k not in {i-1,i+1} mod m.  Lazy CEGAR on the realized DAG (a genuine
    necessary condition, so UNSAT stays a real no-go).

SAT  => a genuine tau=3 DAG whose size-3 conflict graph contains an induced C_m
        (verified directly: tau, the m cyclic conflicts, no chord).  For odd m
        this REFUTES perfection.
UNSAT (at vertex bound N) => no such DAG on <= N vertices (simple digraphs).
"""

from itertools import combinations
from pysat.solvers import Glucose3
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

from verifier import Digraph, min_dicut, sources, dicut_arcs, all_dicuts
from tau3_theory import (minimal_dicuts, conflict_graph_size3, cut_size_profile,
                         chromatic_le_3)


class OddHoleEncoder:
    def __init__(self, m, N, tau=3, symbreak=True, verbose=False):
        assert m >= 3
        self.m = m
        self.N = N
        self.tau = tau
        self.symbreak = symbreak
        self.verbose = verbose
        self.pool = IDPool()
        self.clauses = []      # base + eager tau
        self.lazy = []         # inducedness (CEGAR) clauses, permanent
        self._Ecache = {}      # X(frozenset) -> Evar (E <-> some arc enters X)
        self._Licache = {}     # (X, i) -> LiX var (hole e_i leaves X)
        self._build_base()

    # -- variables --
    def p(self, v, j):
        return self.pool.id(('p', v, j))

    def arc(self, u, w):
        return self.pool.id(('arc', u, w))

    def he(self, u, w, i):
        return self.pool.id(('he', u, w, i))

    def cross(self, u, w, j):
        return self.pool.id(('cross', u, w, j))

    def _pairs(self):
        return [(u, w) for u in range(self.N) for w in range(u + 1, self.N)]

    # -- base encoding --
    def _build_base(self):
        N, m = self.N, self.m
        cl = self.clauses
        pairs = self._pairs()

        # (M) monotone profile on arcs: arc & p[w][j] -> p[u][j]
        for (u, w) in pairs:
            for j in range(m):
                cl.append([-self.arc(u, w), -self.p(w, j), self.p(u, j)])

        # (He) hole-arc selectors
        for (u, w) in pairs:
            hs = [self.he(u, w, i) for i in range(m)]
            for h in hs:
                cl.append([-h, self.arc(u, w)])           # he -> arc
            for h1, h2 in combinations(hs, 2):            # <=1 hole label / arc
                cl.append([-h1, -h2])
            for i in range(m):
                win = {(i - 1) % m, i}                     # cv(e_i) = {i-1, i}
                h = self.he(u, w, i)
                for j in range(m):
                    if j in win:
                        cl.append([-h, self.p(u, j)])      # he -> u in S_j
                        cl.append([-h, -self.p(w, j)])     # he -> w not in S_j
                    else:
                        cl.append([-h, -self.p(u, j), self.p(w, j)])  # cv 0 at j

        # (He-once) each hole label realized by exactly one arc
        for i in range(m):
            lits = [self.he(u, w, i) for (u, w) in pairs]
            enc = CardEnc.equals(lits=lits, bound=1, vpool=self.pool,
                                 encoding=EncType.seqcounter)
            cl.extend(enc.clauses)

        # (Cross) reify cross(u,w,j) <-> arc & p[u][j] & ~p[w][j]
        for (u, w) in pairs:
            for j in range(m):
                c = self.cross(u, w, j)
                cl.append([-c, self.arc(u, w)])
                cl.append([-c, self.p(u, j)])
                cl.append([-c, -self.p(w, j)])
                cl.append([-self.arc(u, w), -self.p(u, j), self.p(w, j), c])

        # (Cut-size) exactly 3 arcs cross each S_j
        for j in range(m):
            lits = [self.cross(u, w, j) for (u, w) in pairs]
            enc = CardEnc.equals(lits=lits, bound=3, vpool=self.pool,
                                 encoding=EncType.seqcounter)
            cl.extend(enc.clauses)

        # (Sym) profiles non-increasing pi(0) >= pi(1) >= ... (WLOG, see c7_exact)
        if self.symbreak:
            for v in range(N - 1):
                A = [self.p(v, j) for j in range(m)]
                B = [self.p(v + 1, j) for j in range(m)]
                cl.extend(self._lex_ge(A, B, tag=v))

    def _lex_ge(self, A, B, tag=0):
        cls = []
        r = len(A)
        peq = [self.pool.id(('lexeq', tag, k)) for k in range(r + 1)]
        cls.append([peq[0]])
        for k in range(r):
            a, b = A[k], B[k]
            cls.append([-peq[k], a, -b])
            eqk = self.pool.id(('lexbit', tag, k))
            cls.append([-eqk, -a, b]); cls.append([-eqk, a, -b])
            cls.append([-a, -b, eqk]); cls.append([a, b, eqk])
            cls.append([-peq[k + 1], peq[k]]); cls.append([-peq[k + 1], eqk])
            cls.append([peq[k + 1], -peq[k], -eqk])
        return cls

    # -- Evar: E_X <-> some arc enters X --
    def _Evar(self, X):
        key = frozenset(X)
        if key in self._Ecache:
            return self._Ecache[key], []
        E = self.pool.id(('E', tuple(sorted(X))))
        enter = [self.arc(u, w) for u in range(self.N)
                 for w in range(u + 1, self.N) if w in X and u not in X]
        cls = [[-E] + enter] if enter else [[-E]]
        for e in enter:
            cls.append([-e, E])
        self._Ecache[key] = E
        return E, cls

    def _leave_lits(self, X):
        return [self.arc(u, w) for u in range(self.N)
                for w in range(u + 1, self.N) if u in X and w not in X]

    # -- eager tau: for every nontrivial X, E_X OR atleast_tau(leave) --
    def _tau_clauses(self, X):
        E, cls = self._Evar(X)
        leave = self._leave_lits(X)
        lits = list(leave) + [E] * self.tau
        if len(lits) < self.tau:
            cls.append([])
        else:
            enc = CardEnc.atleast(lits=lits, bound=self.tau, vpool=self.pool,
                                  encoding=EncType.seqcounter)
            cls.extend(enc.clauses)
        return cls

    def build_eager_tau(self):
        from itertools import combinations as _c
        verts = list(range(self.N))
        for size in range(1, self.N):
            for X in _c(verts, size):
                self.clauses.extend(self._tau_clauses(frozenset(X)))

    def build_eager_tau_upto(self, kmax):
        """Enforce tau only through |X|<=kmax or |X|>=N-kmax (obstruction
        localization, as in c7_exact)."""
        from itertools import combinations as _c
        verts = list(range(self.N))
        for size in range(1, self.N):
            if size > kmax and size < self.N - kmax:
                continue
            for X in _c(verts, size):
                self.clauses.extend(self._tau_clauses(frozenset(X)))

    # -- LiX: hole arc e_i leaves X --
    def _LiX(self, X, i):
        key = (frozenset(X), i)
        if key in self._Licache:
            return self._Licache[key], []
        L = self.pool.id(('LiX', tuple(sorted(X)), i))
        outslots = [self.he(u, w, i) for u in range(self.N)
                    for w in range(u + 1, self.N) if u in X and w not in X]
        cls = [[-L] + outslots] if outslots else [[-L]]
        for h in outslots:
            cls.append([-h, L])
        self._Licache[key] = L
        return L, cls

    def _induced_clauses(self, X, i, k):
        """Forbid: X down-set, e_i and e_k both leave X, <=3 arcs leave X
        (=> size-3 dicut carrying a chord).  Encoded as
           atleast_4( leave(X) + 4*[E_X] + 4*[~LiX] + 4*[~LkX] ).
        A genuine necessary condition, so UNSAT stays a real no-go."""
        E, c1 = self._Evar(X)
        Li, c2 = self._LiX(X, i)
        Lk, c3 = self._LiX(X, k)
        cls = c1 + c2 + c3
        leave = self._leave_lits(X)
        lits = list(leave) + [E] * 4 + [-Li] * 4 + [-Lk] * 4
        enc = CardEnc.atleast(lits=lits, bound=4, vpool=self.pool,
                              encoding=EncType.seqcounter)
        cls.extend(enc.clauses)
        return cls

    def build_eager_induced(self):
        """EAGER, COMPLETE inducedness: for EVERY nontrivial vertex set X and
        every non-adjacent hole pair (i,k), forbid 'X down-set & e_i,e_k leave X
        & <=3 leave' (a chord-bearing size-3 dicut).  A single definitive solve,
        no CEGAR loop.  Each clause is a true necessary condition."""
        from itertools import combinations as _c
        verts = list(range(self.N))
        nonadj = [(i, k) for i in range(self.m) for k in range(i + 1, self.m)
                  if not self._adjacent(i, k)]
        for size in range(1, self.N):
            for Xt in _c(verts, size):
                X = frozenset(Xt)
                for (i, k) in nonadj:
                    self.clauses.extend(self._induced_clauses(X, i, k))

    def solve_eager_full(self, kmax=None, induced=True):
        """One definitive solve with eager tau (+ eager inducedness).  Returns
        ('SAT',(D,hole_idx,hole_uw)) or ('UNSAT',None)."""
        if kmax is None:
            self.build_eager_tau()
        else:
            self.build_eager_tau_upto(kmax)
        if induced:
            self.build_eager_induced()
        solver = Glucose3()
        for c in self.clauses:
            solver.add_clause(c)
        sat = solver.solve()
        if not sat:
            solver.delete()
            return ('UNSAT', None)
        model = solver.get_model()
        solver.delete()
        D, mset, hole_idx, hole_uw = self.model_to_dag(model)
        return ('SAT', (D, hole_idx, hole_uw))

    # -- model -> DAG + hole-arc map --
    def model_to_dag(self, model):
        mset = set(l for l in model if l > 0)
        arcs = []
        idx = {}
        for u in range(self.N):
            for w in range(u + 1, self.N):
                if self.arc(u, w) in mset:
                    idx[(u, w)] = len(arcs)
                    arcs.append((u, w))
        hole_idx = [None] * self.m
        hole_uw = [None] * self.m
        for i in range(self.m):
            for (u, w) in arcs:
                if self.he(u, w, i) in mset:
                    hole_idx[i] = idx[(u, w)]
                    hole_uw[i] = (u, w)
                    break
        return Digraph(self.N, arcs), mset, hole_idx, hole_uw

    def _adjacent(self, i, k):
        d = (i - k) % self.m
        return d == 1 or d == self.m - 1

    def find_chord_violations(self, D, hole_idx):
        """Return list of (X, i, k): a size-3 dicut delta^+(X) carrying two
        non-adjacent hole arcs e_i, e_k."""
        pos = {a: i for i, a in enumerate(hole_idx)}   # arc-index -> hole label
        viol = []
        for S in sources(D):
            cut = dicut_arcs(D, S)
            if len(cut) != 3:
                continue
            hs = [pos[a] for a in cut if a in pos]
            for i, k in combinations(hs, 2):
                if not self._adjacent(i, k):
                    viol.append((frozenset(S), i, k))
        return viol

    # -- main solve (eager tau, lazy inducedness) --
    def solve(self, eager_tau=True, kmax=None, max_rounds=5000,
              time_budget=None, log=None, check_induced=True):
        """check_induced=False returns SAT on the first tau-valid model WITHOUT
        forbidding chords -- i.e. decides realizability of the cyclic size-3 cut
        STRUCTURE alone (chorded or not).  With check_induced=True the CEGAR
        forbids chords, deciding a genuine INDUCED C_m."""
        import time as _t
        t0 = _t.time()
        if eager_tau:
            if kmax is None:
                self.build_eager_tau()
            else:
                self.build_eager_tau_upto(kmax)
        solver = Glucose3()
        for c in self.clauses:
            solver.add_clause(c)
        pushed = 0
        for rnd in range(max_rounds):
            while pushed < len(self.lazy):
                solver.add_clause(self.lazy[pushed]); pushed += 1
            if time_budget is not None and _t.time() - t0 > time_budget:
                solver.delete()
                return ('TIMEOUT', rnd, None)
            if not solver.solve():
                solver.delete()
                return ('UNSAT', rnd, None)
            model = solver.get_model()
            D, mset, hole_idx, hole_uw = self.model_to_dag(model)
            # tau check (belt-and-braces even with eager)
            if not eager_tau:
                tau, wit = min_dicut(D)
                if tau < self.tau:
                    for c in self._tau_clauses(frozenset(wit)):
                        self.lazy.append(c)
                    self._add_small_cuts(D)
                    continue
            viol = [] if not check_induced else \
                self.find_chord_violations(D, hole_idx)
            if not viol:
                solver.delete()
                return ('SAT', rnd, (D, hole_idx, hole_uw, mset))
            for (X, i, k) in viol:
                for c in self._induced_clauses(X, i, k):
                    self.lazy.append(c)
            if self.verbose and (rnd < 5 or rnd % 20 == 0):
                msg = (f"    round {rnd}: {len(viol)} chord-viol "
                       f"lazy={len(self.lazy)} t={_t.time()-t0:.0f}s")
                print(msg, flush=True)
                if log:
                    log.write(msg + "\n"); log.flush()
        solver.delete()
        return ('TIMEOUT', max_rounds, None)

    def _add_small_cuts(self, D):
        seen = set()
        for S in sources(D):
            key = frozenset(S)
            if key in seen:
                continue
            seen.add(key)
            if len(dicut_arcs(D, S)) < self.tau:
                for c in self._tau_clauses(key):
                    self.lazy.append(c)


# ---------------------------------------------------------------------------
# verification of a found DAG
# ---------------------------------------------------------------------------

def verify_oddhole(D, m, hole_idx, verbose=True):
    """Confirm tau=3, the m cyclic conflicts, inducedness (no chord), and report
    the FULL conflict graph's chromatic number and 3-dijoin packability."""
    from verifier import pack_exists, pack_exists_ilp
    tau, _ = min_dicut(D)
    dc = all_dicuts(D)
    prof, mins = cut_size_profile(D, dc)
    V, adj, triples = conflict_graph_size3(mins)
    # conflicts among the designated hole arcs
    holeset = set(hole_idx)
    edges = set()
    for i in range(m):
        a = hole_idx[i]
        for b in adj.get(a, ()):
            if b in holeset:
                edges.add(frozenset((a, b)))
    want = set(frozenset((hole_idx[i], hole_idx[(i + 1) % m])) for i in range(m))
    is_cycle = (edges == want) and len(want) == m
    out = {
        'tau': tau, 'n': D.n, 'm_arcs': D.m,
        'cut_profile': dict(prof), 'num_size3': len(triples),
        'conflict_verts': len(V),
        'hole_edges': len(edges), 'want_edges': len(want),
        'induced_C_m': is_cycle,
        'full_chrom_le3': chromatic_le_3(V, adj),
    }
    if tau == 3:
        out['pack3_sat'] = pack_exists(D, 3, dc)
        out['pack3_ilp'] = pack_exists_ilp(D, 3, dc)
    if verbose:
        print("  VERIFY:", out)
    return out

"""
EXACT realizability encoder for a target size-3 min-cut conflict pattern, as an
actual DAG (tail-in/head-out cut structure), with tau=3 enforced exactly.

Design (see C7_CONSTRUCTION_REPORT.md).  A target "cut family" is a list of cuts
C_0..C_{r-1}, each a subset of hole-arc labels 0..m-1.  We seek a DAG D on N
vertices and down-sets S_0..S_{r-1} with delta^+(S_j) = C_j EXACTLY (as the set
of m hole arcs incident to j), min dicut(D) = 3, so that D's size-3 conflict
graph contains the target pattern.

KEY STRUCTURE (makes the incidence automatic and the encoding exact):
  * Give each vertex v a "profile" p[v] subseteq {0..r-1} = { j : v in S_j }.
  * S_j := { v : j in p[v] }.  For every arc (u,w) we REQUIRE p[w] subseteq p[u]
    (head profile <= tail profile) -- exactly the down-set condition for all S_j
    simultaneously (no arc enters any S_j).
  * An arc (u,w) lies in delta^+(S_j) iff j in p[u] \ p[w].  So the arc's
    "cross-vector" cv = p[u]\p[w].  We force every arc's cross-vector to be
    either EMPTY (an auxiliary arc, p[u]=p[w]) or exactly the incidence vector
    inc_a of some hole arc a (the set { j : a in C_j }); and each nonzero
    incidence vector is realized by EXACTLY ONE arc.  Then
        delta^+(S_j) = { hole arcs a : a in C_j } = C_j exactly,
    so the target pattern is realized for free.  Auxiliary arcs never cross any
    S_j but DO cross other down-sets, which is how tau is raised to 3.

tau = 3 is enforced EXACTLY by lazy CEGAR: solve; build the DAG; run the exact
min_dicut (verifier.py); if some down-set X has |delta^+(X)| < 3 add the sound
permanent clause  [ some arc enters X ]  OR  [ >=3 arcs leave X ]  and resolve.
Every added clause is a true necessary condition, so UNSAT is a genuine no-go up
to the vertex bound N.

Soundness controls (run_controls): K4-pattern -> UNSAT, hub-W5 -> UNSAT (both
proven unrealizable at tau=3), a book/2-triangle and single multi-3-cut -> SAT.
"""

from itertools import combinations
from pysat.solvers import Glucose3
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

from verifier import Digraph, min_dicut, all_dicuts
from tau3_theory import (minimal_dicuts, conflict_graph_size3, cut_size_profile)


# ---------------------------------------------------------------------------
# target cut families
# ---------------------------------------------------------------------------

def cbar7_family():
    """C-bar-7: 7 hole arcs (= windows), 7 cuts (= triangles).  Hole arc s
    (window {s,s+1,s+2}) is incident to cut j iff j in {s,s+1,s+2}."""
    r = 7
    m = 7
    # cut_j = { hole arcs a : j in window(a) } ; window(a) = {a,a+1,a+2}
    C = [set() for _ in range(r)]
    for a in range(m):
        for k in range(3):
            j = (a + k) % 7
            C[j].add(a)
    return m, r, [frozenset(c) for c in C]


def k4_family():
    """K4 pattern: 4 hole arcs, 4 cuts = the four 3-subsets.  Proven UNSAT."""
    arcs = [0, 1, 2, 3]
    cuts = [frozenset(t) for t in combinations(arcs, 3)]
    return 4, len(cuts), cuts


def hub_w5_family():
    """Hub-centered W5: arcs H=0, r0..r4 = 1..5.  Cuts {H, r_i, r_{i+1}}.
    Proven UNSAT."""
    H = 0
    R = [1, 2, 3, 4, 5]
    cuts = [frozenset([H, R[i], R[(i + 1) % 5]]) for i in range(5)]
    return 6, len(cuts), cuts


def k33_family():
    """Oriented K_{3,3}: 9 hole arcs a_{ij}=3i+j (L_i->R_j), 6 cuts = 3 out-stars
    (L_i) + 3 in-stars (R_j).  Conflict graph = rook's graph L(K33), tau=3,
    realizable at N=6.  Positive control -> expect SAT."""
    def a(i, j):
        return 3 * i + j
    cuts = []
    for i in range(3):                       # out-star of L_i
        cuts.append(frozenset(a(i, j) for j in range(3)))
    for j in range(3):                       # in-star of R_j
        cuts.append(frozenset(a(i, j) for i in range(3)))
    return 9, 6, cuts


def book_family():
    """Two triangles sharing an edge {0,1}: cuts {0,1,2},{0,1,3}.  Realizable
    (comparable down-sets) -> expect SAT."""
    cuts = [frozenset([0, 1, 2]), frozenset([0, 1, 3])]
    return 4, len(cuts), cuts


def single_family():
    """One 3-cut {0,1,2}.  Realizable (multigraph) -> expect SAT."""
    return 3, 1, [frozenset([0, 1, 2])]


# ---------------------------------------------------------------------------
# incidence vectors of hole arcs
# ---------------------------------------------------------------------------

def inc_vectors(m, r, cuts):
    """inc[a] = tuple over j=0..r-1 of 1 if a in cuts[j] else 0."""
    return [tuple(1 if a in cuts[j] else 0 for j in range(r)) for a in range(m)]


# ---------------------------------------------------------------------------
# exact encoder with lazy tau CEGAR
# ---------------------------------------------------------------------------

class ExactEncoder:
    def __init__(self, m, r, cuts, N, allow_multi=False, tau=3, verbose=False,
                 symbreak=True):
        self.m, self.r, self.cuts = m, r, cuts
        self.N = N
        self.tau = tau
        self.verbose = verbose
        self.allow_multi = allow_multi
        self.symbreak = symbreak
        self.inc = inc_vectors(m, r, cuts)
        self.pool = IDPool()
        self.clauses = []          # base clauses
        self.lazy = []             # tau clauses added by CEGAR (permanent)
        self._build_base()

    # -- variable helpers --
    def p(self, v, j):             # vertex v in S_j
        return self.pool.id(('p', v, j))

    def arc(self, u, w):           # arc u->w present (u<w)
        return self.pool.id(('arc', u, w))

    def y(self, u, w, a):          # arc (u,w) realizes hole-arc a's incidence
        return self.pool.id(('y', u, w, a))

    def yz(self, u, w):            # arc (u,w) is auxiliary (empty cross-vector)
        return self.pool.id(('yz', u, w))

    def _pairs(self):
        return [(u, w) for u in range(self.N) for w in range(u + 1, self.N)]

    def _build_base(self):
        N, r, m = self.N, self.r, self.m
        cl = self.clauses
        pairs = self._pairs()

        # (A) monotone profile on arcs: arc(u,w) & p[w][j] -> p[u][j]
        for (u, w) in pairs:
            for j in range(r):
                cl.append([-self.arc(u, w), -self.p(w, j), self.p(u, j)])

        # (B) every present arc has a cross-vector in {empty} U {inc_a};
        #     absent arc -> no selector.  Exactly-one selector iff arc present.
        for (u, w) in pairs:
            sels = [self.yz(u, w)] + [self.y(u, w, a) for a in range(m)]
            # arc <-> exactly one selector
            # arc -> OR sels
            cl.append([-self.arc(u, w)] + sels)
            # each selector -> arc
            for s in sels:
                cl.append([-s, self.arc(u, w)])
            # at most one selector
            for s1, s2 in combinations(sels, 2):
                cl.append([-s1, -s2])
            # selector fixes the cross-vector:
            #   cv[j] = p[u][j] & ~p[w][j].  Given monotone (A), p[u][j]&~p[w][j]
            #   equals "p[u][j] and not p[w][j]".  We tie it to inc.
            # auxiliary: cv = 0 for all j  ->  p[u][j] == p[w][j]
            for j in range(r):
                # yz -> (p[u][j] -> p[w][j]) [with (A) gives equality]
                cl.append([-self.yz(u, w), -self.p(u, j), self.p(w, j)])
            for a in range(m):
                inca = self.inc[a]
                for j in range(r):
                    if inca[j] == 1:
                        # y(a) -> p[u][j] & ~p[w][j]
                        cl.append([-self.y(u, w, a), self.p(u, j)])
                        cl.append([-self.y(u, w, a), -self.p(w, j)])
                    else:
                        # y(a) -> (p[u][j] -> p[w][j])   (cross 0 at j)
                        cl.append([-self.y(u, w, a), -self.p(u, j), self.p(w, j)])

        # (C) each nonzero incidence vector realized by EXACTLY one arc.
        for a in range(m):
            lits = [self.y(u, w, a) for (u, w) in pairs]
            if self.allow_multi:
                cl.append(lits)  # at least one
            else:
                enc = CardEnc.equals(lits=lits, bound=1, vpool=self.pool,
                                     encoding=EncType.seqcounter)
                cl.extend(enc.clauses)

        # (D) each S_j nontrivial: some vertex in, some vertex out.
        for j in range(r):
            cl.append([self.p(v, j) for v in range(N)])           # nonempty
            cl.append([-self.p(v, j) for v in range(N)])          # not full

        # (E) SYMMETRY BREAK.  Every arc has profile(head) subseteq profile(tail),
        #     so ordering vertices by profile-as-integer (coord 0 = most sig bit)
        #     DESCENDING is always a valid topological order (ties = intra-class
        #     topo order).  Hence WLOG profiles are non-increasing:
        #        pi(0) >= pi(1) >= ... >= pi(N-1)   (lexicographic on bits).
        if self.symbreak:
            for v in range(N - 1):
                A = [self.p(v, j) for j in range(r)]   # bit j, j=0 most sig
                B = [self.p(v + 1, j) for j in range(r)]
                cl.extend(self._lex_ge(A, B, tag=v))

    def _lex_ge(self, A, B, tag=0):
        """Clauses forcing bitvector A >= B lexicographically (A[0] most sig).
        Prevents A<B: forbid 'prefix equal up to k-1 AND a_k=0,b_k=1' for all k."""
        cls = []
        r = len(A)
        # p[k] = (A[i]==B[i] for all i<k).  p[0] = True (represented implicitly).
        peq = [None] * (r + 1)   # peq[k] var meaning prefix 0..k-1 all equal
        for k in range(r + 1):
            peq[k] = self.pool.id(('lexeq', tag, k))
        # peq[0] true
        cls.append([peq[0]])
        for k in range(r):
            a, b = A[k], B[k]
            # forbid peq[k] & ~a & b   (first diff at k with a<b)
            cls.append([-peq[k], a, -b])
            # peq[k+1] <-> peq[k] & (a==b)
            # (a==b): (a&b) | (~a&~b).  Define eqk.
            eqk = self.pool.id(('lexbit', tag, k))
            # eqk -> (a->b) and (b->a)
            cls.append([-eqk, -a, b]); cls.append([-eqk, a, -b])
            # (a==b) -> eqk :  (~a|~b|eqk)&(a|b|eqk)  covers both equal cases
            cls.append([-a, -b, eqk]); cls.append([a, b, eqk])
            # peq[k+1] = peq[k] & eqk
            cls.append([-peq[k + 1], peq[k]]); cls.append([-peq[k + 1], eqk])
            cls.append([peq[k + 1], -peq[k], -eqk])
        return cls

    # -- lazy tau constraint for a specific vertex subset X --
    def add_tau_clause(self, X):
        """Add:  (some arc enters X)  OR  (>=tau arcs leave X).  X: frozenset."""
        N = self.N
        enter = []
        leave = []
        for u in range(N):
            for w in range(u + 1, N):
                a = self.arc(u, w)
                # arc u->w ; enters X if w in X, u not in X
                if w in X and u not in X:
                    enter.append(a)
                if u in X and w not in X:
                    leave.append(a)
        # We want: enter_present OR atleast_tau(leave).
        # Introduce aux var E = OR(enter).  Then need E OR atleast_tau(leave).
        # atleast_tau(leave): use a "slack" trick -- add tau-1 fresh blockers?
        # Simpler: encode "E OR atleast_tau(leave)" as: for every (|leave|-tau+1)
        # -subset missing, ... -> use CardEnc on (leave + [not E as a big lit]).
        # Cleanest: reify E, then atleast_tau over leave OR E:
        #   introduce b = OR(enter). Clause (b OR enter_i is implied). We need
        #   card atleast tau on leave under assumption ~b. Use:
        #   add (enter... ) as extra "satisfiers": atleast_tau(leave + enter*BIG)
        # Trick: atleast_tau( leave + [E repeated tau times] ) where E=OR(enter).
        Evar = self.pool.id(('E', tuple(sorted(X))))
        cls = []
        # E <-> OR(enter):  (~E OR enter...) and (enter_i -> E)
        cls.append([-Evar] + enter if enter else [-Evar])
        for e in enter:
            cls.append([-e, Evar])
        # atleast tau of (leave + E,E,...tau copies): if E true, trivially sat.
        lits = list(leave) + [Evar] * self.tau
        if len(lits) < self.tau:
            # impossible to ever satisfy -> forces UNSAT (X can't reach tau)
            cls.append([])  # empty clause = contradiction
        else:
            enc = CardEnc.atleast(lits=lits, bound=self.tau, vpool=self.pool,
                                  encoding=EncType.seqcounter)
            cls.extend(enc.clauses)
        self.lazy.extend(cls)
        return cls

    # -- EAGER tau: add "no arc enters X => >=tau leave X" for ALL nontrivial X.
    #    Makes tau>=tau a hard constraint (no CEGAR).  Feasible for N<=~14.
    def build_eager_tau(self):
        from itertools import combinations as _comb
        N = self.N
        verts = list(range(N))
        for size in range(1, N):
            for X in _comb(verts, size):
                Xs = frozenset(X)
                for cl in self._tau_clauses(Xs):
                    self.clauses.append(cl)

    def build_eager_tau_upto(self, kmax):
        """Enforce tau only via subsets X with |X|<=kmax or |X|>=N-kmax (both
        ends).  Used to localize which cut sizes drive UNSAT."""
        from itertools import combinations as _comb
        N = self.N
        verts = list(range(N))
        for size in range(1, N):
            if size > kmax and size < N - kmax:
                continue
            for X in _comb(verts, size):
                for cl in self._tau_clauses(frozenset(X)):
                    self.clauses.append(cl)

    def solve_eager_upto(self, kmax, time_budget=None):
        self.build_eager_tau_upto(kmax)
        solver = Glucose3()
        for c in self.clauses:
            solver.add_clause(c)
        sat = solver.solve()
        res = ('UNSAT', 0, None)
        if sat:
            model = solver.get_model()
            D, mset = self.model_to_dag(model)
            res = ('SAT', 0, (D, mset))
        solver.delete()
        return res

    def _tau_clauses(self, X):
        """Return clauses encoding: (some arc enters X) OR (>=tau arcs leave X)."""
        N = self.N
        enter, leave = [], []
        for u in range(N):
            for w in range(u + 1, N):
                a = self.arc(u, w)
                if w in X and u not in X:
                    enter.append(a)
                if u in X and w not in X:
                    leave.append(a)
        Evar = self.pool.id(('E', tuple(sorted(X))))
        cls = []
        cls.append([-Evar] + enter if enter else [-Evar])
        for e in enter:
            cls.append([-e, Evar])
        lits = list(leave) + [Evar] * self.tau
        if len(lits) < self.tau:
            cls.append([])
        else:
            enc = CardEnc.atleast(lits=lits, bound=self.tau, vpool=self.pool,
                                  encoding=EncType.seqcounter)
            cls.extend(enc.clauses)
        return cls

    def solve_eager(self, time_budget=None):
        """Single definitive solve with tau enforced eagerly.  Returns
        ('SAT',0,(D,mset)) or ('UNSAT',0,None)."""
        self.build_eager_tau()
        solver = Glucose3()
        for c in self.clauses:
            solver.add_clause(c)
        sat = solver.solve()
        if not sat:
            solver.delete()
            return ('UNSAT', 0, None)
        model = solver.get_model()
        solver.delete()
        D, mset = self.model_to_dag(model)
        tau, _ = min_dicut(D)
        assert tau >= self.tau, f"eager tau failed: tau={tau}"
        return ('SAT', 0, (D, mset))

    # -- build a Digraph from a model --
    def model_to_dag(self, model):
        mset = set(l for l in model if l > 0)
        arcs = []
        for u in range(self.N):
            for w in range(u + 1, self.N):
                if self.arc(u, w) in mset:
                    arcs.append((u, w))
        return Digraph(self.N, arcs), mset

    def downsets_from_model(self, mset):
        S = []
        for j in range(self.r):
            S.append(frozenset(v for v in range(self.N) if self.p(v, j) in mset))
        return S

    # -- main solve with CEGAR (persistent incremental solver) --
    def solve(self, max_rounds=20000, time_budget=None, log=None):
        import time as _t
        t0 = _t.time()
        solver = Glucose3()
        for c in self.clauses:
            solver.add_clause(c)
        pushed = 0  # number of self.lazy clauses already given to solver
        for rnd in range(max_rounds):
            # push any newly-recorded lazy clauses
            while pushed < len(self.lazy):
                solver.add_clause(self.lazy[pushed])
                pushed += 1
            if time_budget is not None and _t.time() - t0 > time_budget:
                solver.delete()
                return ('TIMEOUT', rnd, None)
            sat = solver.solve()
            if not sat:
                solver.delete()
                return ('UNSAT', rnd, None)
            model = solver.get_model()
            D, mset = self.model_to_dag(model)
            tau, witness = min_dicut(D)
            if tau == float('inf'):
                self._block_arcset(D)
                continue
            if tau >= self.tau:
                solver.delete()
                return ('SAT', rnd, (D, mset))
            before = len(self.lazy)
            self.add_tau_clause(frozenset(witness))
            self._add_all_small_cuts(D)
            if self.verbose and (rnd % 20 == 0 or rnd < 5):
                msg = (f"    round {rnd}: tau={tau} |X|={len(witness)} "
                       f"lazy={len(self.lazy)} t={_t.time()-t0:.0f}s")
                print(msg, flush=True)
                if log:
                    log.write(msg + "\n"); log.flush()
            if len(self.lazy) == before:
                self._block_arcset(D)
        solver.delete()
        return ('TIMEOUT', max_rounds, None)

    def _add_all_small_cuts(self, D):
        """Add tau-clauses for every nontrivial source of D with cut < tau."""
        from verifier import sources, dicut_arcs
        seen = set()
        for S in sources(D):
            key = frozenset(S)
            if key in seen:
                continue
            seen.add(key)
            cut = dicut_arcs(D, S)
            if len(cut) < self.tau:
                self.add_tau_clause(key)

    def _block_arcset(self, D):
        arcset = set(D.arcs)
        lits = []
        for u in range(self.N):
            for w in range(u + 1, self.N):
                if (u, w) in arcset:
                    lits.append(-self.arc(u, w))
                else:
                    lits.append(self.arc(u, w))
        self.lazy.append(lits)


# ---------------------------------------------------------------------------
# full verification of a found DAG (jackpot protocol front half)
# ---------------------------------------------------------------------------

def verify_candidate(D, target_m, target_r, target_cuts, verbose=True):
    """Confirm: tau=3, the size-3 conflict graph contains the target pattern,
    and (decisive) 3 disjoint dijoins DO NOT exist.  Returns dict."""
    from verifier import pack_exists, pack_exists_ilp
    tau, _ = min_dicut(D)
    dc = all_dicuts(D)
    prof, mins = cut_size_profile(D, dc)
    V, adj, triples = conflict_graph_size3(mins)
    out = {'tau': tau, 'n': D.n, 'm': D.m, 'cut_profile': dict(prof),
           'num_size3_cuts': len(triples), 'conflict_verts': len(V)}
    # chromatic number > 3 ?
    from tau3_theory import chromatic_le_3
    out['chrom_le3'] = chromatic_le_3(V, adj)
    if tau == 3:
        out['pack3_sat'] = pack_exists(D, 3, dc)
        out['pack3_ilp'] = pack_exists_ilp(D, 3, dc)
    if verbose:
        print("  VERIFY:", out)
    return out

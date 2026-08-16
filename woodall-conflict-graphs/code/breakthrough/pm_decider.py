"""
SOUND decider for the finite condition P_m (perfection / Woodall tau=3 odd-hole side).

WHAT P_m IS (paper main.tex, Def. P_m + Lemma suffbound):
  P_m: there is a placement of the g-arcs (partitioning Z_m) and hole-arc tail
  profiles such that (A) tau(H_m) >= 3 and (B) no down-set of H_m has cut exactly
  3 carrying two non-adjacent hole-arcs.
  P_m infeasible  ==>  no induced C_m at tau=3, for ALL N   (Odd-hole Reduction Lemma).
  Sufficiency bound (Lemma suffbound): P_m infeasible  <=>  the PROFILE-RELAXATION
  is UNSAT at N = 2m+1.

THE SOUNDNESS BUG WE MUST NOT REPEAT (scratch_profile_relax.py):
  The CEGAR there learned, for a concrete vertex set X that was profile-defined in
  ONE model, the UNCONDITIONAL clause "X is not a down-set OR >=3 arcs leave X".
  That clause is valid for genuine tau=3 digraphs but STRONGER than the profile-
  relaxation's model-dependent constraint (which fires ONLY when X is profile-
  defined). A legitimate relaxation model can have that same concrete X as a
  NON-profile-defined down-set of cut < 3 (monotonicity padding makes such), and
  the clause wrongly excludes it -> spurious UNSAT.

THE FIX (this file) -- a GUARDED eager encoding:
  For EVERY vertex subset X (eager, all 2^N of them at N=2m+1) add the constraint
       X is a profile-defined down-set  ==>  >=3 arcs leave X          (tau)
       X is a profile-defined down-set carrying hole-arcs e_i,e_k (i,k
       non-adjacent)                    ==>  >=4 arcs leave X          (no chord)
  The guard "X is profile-defined" is encoded TIGHTLY via reified equality vars:
       eq(u,v)  <->  pi(u) = pi(v)             (both directions)
       NPD_X    <->  OR over cross-pairs (u in X, v notin X) of eq(u,v)
  and NPD_X (repeated) is added as an ESCAPE literal to the at-least cardinality
  constraint. If X is not profile-defined (some equal-profile cross pair) NPD_X is
  forced true -> the cut constraint is vacuous, exactly as the relaxation demands.
  If X IS profile-defined, all cross eq are false -> NPD_X forced false -> the cut
  constraint is active. Non-down-sets escape via E_X (some arc enters X), as before.

WHY THIS IS SOUND FOR UNSAT (the property we need):
  Every genuine profile-relaxation model satisfies all clauses (a profile-defined
  down-set has cut >= 3 by definition of the relaxation; NPD_X is forced false there
  so nothing spurious is required; non-profile-defined / non-down-set X escape). So
  the encoding admits EVERY genuine relaxation model. Hence UNSAT ==> no relaxation
  model at N=2m+1 ==> (Lemma suffbound) P_m infeasible ==> no induced C_m for all N.

WHY IT IS ALSO COMPLETE (exact decider, so SAT is meaningful too):
  A satisfying assignment obeys the base clauses (profiles monotone, hole selectors,
  cut-exactness) AND the guarded cut/chord clauses for every profile-defined down-set
  -> it is a genuine relaxation model -> P_m feasible. So SAT <=> P_m feasible and
  UNSAT <=> P_m infeasible, at N = 2m+1.

CONTROLS (must hold or the encoding is wrong):
  Even m realize (C6 = L(K33), C8): the relaxation MUST be SAT (P_m feasible).
  Odd m: whatever the solver says is the sound verdict.
"""

from itertools import combinations
from pysat.solvers import Glucose3
from pysat.card import CardEnc, EncType
from oddhole_exact import OddHoleEncoder


class RelaxEncoder(OddHoleEncoder):
    """OddHoleEncoder with tau / inducedness enforced ONLY on profile-defined
    down-sets (the profile-relaxation), via the guarded eager encoding above."""

    def __init__(self, m, N, tau=3, symbreak=True, verbose=False):
        super().__init__(m, N, tau=tau, symbreak=symbreak, verbose=verbose)
        self._npd_cache = {}
        self._build_eq()

    # -- eq(u,v) <-> pi(u) = pi(v) --------------------------------------------
    def eq(self, u, v):
        a, b = (u, v) if u < v else (v, u)
        return self.pool.id(('eq', a, b))

    def _build_eq(self):
        """Reify eq(u,v) <-> AND_j (p(u,j) <-> p(v,j)) for all vertex pairs."""
        cl = self.clauses
        for u in range(self.N):
            for v in range(u + 1, self.N):
                e = self.eq(u, v)
                bits = []
                for j in range(self.m):
                    pu, pv = self.p(u, j), self.p(v, j)
                    # per-coordinate agreement literal a_j <-> (pu <-> pv)
                    a = self.pool.id(('eqbit', u, v, j))
                    cl.append([-a, -pu, pv]); cl.append([-a, pu, -pv])
                    cl.append([a, -pu, -pv]); cl.append([a, pu, pv])
                    # eq -> a_j
                    cl.append([-e, a])
                    bits.append(a)
                # (AND a_j) -> eq
                cl.append([e] + [-a for a in bits])

    # -- NPD_X <-> "X is NOT profile-defined" (some equal-profile cross pair) --
    def _NPD(self, X):
        key = frozenset(X)
        if key in self._npd_cache:
            return self._npd_cache[key], []
        npd = self.pool.id(('NPD', tuple(sorted(X))))
        cross = [self.eq(u, v) for u in X for v in range(self.N) if v not in X]
        # dedup (eq is unordered); each cross pair counted once is fine
        cross = list(dict.fromkeys(cross))
        cls = []
        for e in cross:
            cls.append([-e, npd])                 # eq -> NPD  (X not profile-defined)
        cls.append([-npd] + cross if cross else [-npd])   # NPD -> OR eq
        self._npd_cache[key] = npd
        return npd, cls

    # -- GUARDED tau: profile-defined down-set X ==> >= tau arcs leave X -------
    def _tau_clauses(self, X):
        E, cls = self._Evar(X)
        npd, c2 = self._NPD(X)
        cls = cls + c2
        leave = self._leave_lits(X)
        # escape via E_X (not a down-set) OR NPD_X (not profile-defined)
        lits = list(leave) + [E] * self.tau + [npd] * self.tau
        enc = CardEnc.atleast(lits=lits, bound=self.tau, vpool=self.pool,
                              encoding=EncType.seqcounter)
        cls.extend(enc.clauses)
        return cls

    # -- GUARDED inducedness: profile-defined down-set carrying a non-adjacent
    #    hole pair ==> >= 4 arcs leave X (so a chord cannot sit in a size-3 cut) -
    def _induced_clauses(self, X, i, k):
        E, c1 = self._Evar(X)
        Li, c2 = self._LiX(X, i)
        Lk, c3 = self._LiX(X, k)
        npd, c4 = self._NPD(X)
        cls = c1 + c2 + c3 + c4
        leave = self._leave_lits(X)
        lits = (list(leave) + [E] * 4 + [-Li] * 4 + [-Lk] * 4 + [npd] * 4)
        enc = CardEnc.atleast(lits=lits, bound=4, vpool=self.pool,
                              encoding=EncType.seqcounter)
        cls.extend(enc.clauses)
        return cls


def decide_Pm(m, N=None, induced=True, verbose=True):
    """Decide the profile-relaxation (= P_m at the sufficiency bound) at N.
    Returns ('SAT'|'UNSAT', N, payload). SAT payload = (D, hole_idx, hole_uw)."""
    if N is None:
        N = 2 * m + 1
    enc = RelaxEncoder(m, N, symbreak=True)
    enc.build_eager_tau()
    if induced:
        enc.build_eager_induced()
    solver = Glucose3()
    for c in enc.clauses:
        solver.add_clause(c)
    sat = solver.solve()
    if not sat:
        solver.delete()
        if verbose:
            print(f"  C_{m} profile-relaxation N={N}: UNSAT  "
                  f"(=> P_{m} INFEASIBLE => no induced C_{m} at tau=3 for all N)")
        return ('UNSAT', N, None)
    model = solver.get_model()
    solver.delete()
    D, mset, hole_idx, hole_uw = enc.model_to_dag(model)
    if verbose:
        print(f"  C_{m} profile-relaxation N={N}: SAT  (=> P_{m} FEASIBLE; "
              f"relaxation has a model, no all-N exclusion from this route)")
    return ('SAT', N, (enc, model, D, mset, hole_idx, hole_uw))


if __name__ == "__main__":
    import sys, time
    m = int(sys.argv[1])
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 2 * m + 1
    ind = (len(sys.argv) <= 3 or sys.argv[3] != "noinduced")
    t0 = time.time()
    st, Nn, payload = decide_Pm(m, N=N, induced=ind)
    print(f"C_{m} N={Nn} induced={ind}: {st}  ({time.time()-t0:.1f}s)")

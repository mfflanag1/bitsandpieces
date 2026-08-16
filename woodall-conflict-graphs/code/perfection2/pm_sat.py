"""SOUND + COMPLETE decider for P_m, scalable to m = 8.

Same finite object as pm_enum.py (see its docstring) but decided by a STATIC CNF
plus exact model verification.  There is NO clause learning keyed to a model:
every clause is either

  (i)  a static necessary condition of P_m feasibility, instantiated for a
       coordinate set S subseteq Z_m -- a FIXED, model-independent index set; or
  (ii) a blocking clause for one COMPLETE assignment that the exact checker has
       already proven P_m-infeasible.

Both kinds are valid for every P_m-feasible configuration, so UNSAT is a sound
proof of P_m infeasibility; and since (i) are necessary and (ii) only remove
assignments certified infeasible, no feasible configuration is ever excluded --
so the decision is complete as well.

------------------------------------------------------------------------------
THE STATIC CLAUSES
------------------------------------------------------------------------------
For nonempty S subseteq Z_m put B_S = {P in R : S subseteq P}: a down-set of H_m
with delta^+(B_S) = {a : S subseteq T_a, cv_a cap S != empty} (heads never gain
coordinates).  Write C_S = {a : cv_a cap S != empty} -- determined by S and the
FIXED cross-vectors, not by the model.  Let in(a,S) <-> S subseteq T_a.  Then

  (N1)  in(a,S)  ->  sum_{b in C_S} in(b,S) >= 3            [tau(H_m) >= 3]
  (N2)  in(i,S) & in(k,S)  ->  sum_{b in C_S} in(b,S) >= 4
                    for hole labels i,k in C_S non-adjacent  [no chord]

(N1): if some tail contains S then B_S is nonempty, and it is proper because
head(e_j) omits j for j in S; so B_S is a nontrivial down-set and tau >= 3
applies.  (N2): if additionally the cut has size exactly 3 and carries the
non-adjacent hole arcs e_i, e_k, that is a profile-defined chord.

These are necessary but NOT sufficient (they only see the coordinate-generated
down-sets B_S), so every satisfying model is handed to the exact checker, which
enumerates EVERY down-set of H_m.
"""

import sys
import time
from itertools import combinations

from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose3, Cadical153

from pm_enum import set_partitions, Config


def canon_partition(m, blocks):
    """Canonical form of a partition of Z_m under the dihedral group D_m.

    A rotation j -> j+t maps the hole window {i-1,i} to {i-1+t, i+t}, i.e.
    relabels e_i as e_{i+t}; the reflection j -> -j maps {i-1,i} to {-i,-i+1},
    the window of e_{1-i}.  Both preserve the whole P_m structure, so partitions
    in one D_m orbit give isomorphic instances."""
    best = None
    for t in range(m):
        for s in (1, -1):
            img = []
            for b in blocks:
                nb = 0
                for j in range(m):
                    if (b >> j) & 1:
                        nb |= 1 << ((s * j + t) % m)
                img.append(nb)
            key = tuple(sorted(img))
            if best is None or key < best:
                best = key
    return best


def dedup_partitions(m):
    seen = {}
    for blocks in set_partitions(m):
        k = canon_partition(m, blocks)
        if k not in seen:
            seen[k] = list(blocks)
    return list(seen.values())


class PmInstance:
    """One (m, g-block-partition) instance."""

    def __init__(self, m, blocks, solver_name='g3', gen_order=2,
                 chords=True):
        self.m = m
        self.blocks = blocks
        self.gen_order = gen_order
        self.chords = chords
        self.full = (1 << m) - 1
        windows = [((1 << ((i - 1) % m)) | (1 << i)) for i in range(m)]
        self.cvs = windows + list(blocks)
        self.labels = list(range(m)) + [None] * len(blocks)
        self.n = len(self.cvs)
        self.pool = IDPool()
        self.clauses = []
        self.solver_name = solver_name
        self._build()

    def t(self, a, j):
        return self.pool.id(('t', a, j))

    def inv(self, a, S):
        return self.pool.id(('in', a, S))

    def anyv(self, S):
        return self.pool.id(('any', S))

    def _build(self):
        m, n, full = self.m, self.n, self.full
        cl = self.clauses
        # forced tail bits: cv_a subseteq T_a
        for a in range(n):
            for j in range(m):
                if (self.cvs[a] >> j) & 1:
                    cl.append([self.t(a, j)])
        # reify in(a,S) <-> AND_{j in S} t(a,j)
        for S in range(1, full + 1):
            bits = [j for j in range(m) if (S >> j) & 1]
            for a in range(n):
                v = self.inv(a, S)
                for j in bits:
                    cl.append([-v, self.t(a, j)])
                cl.append([v] + [-self.t(a, j) for j in bits])
        for G in self.generator_sets():
            self._family_constraints(G)

    def generator_sets(self):
        """Antichains G of nonempty subsets of Z_m, |G| <= gen_order.

        Each G indexes the up-closed family U_G = union of up(S), S in G, hence
        the down-set B_G = {P in R : P in U_G} of H_m.  |G| = 1 gives the
        coordinate down-sets B_S of Lemma lem:Hmodular; |G| = 2 gives their
        pairwise JOINS, which is precisely the modularity-forced sublattice the
        paper localises the obstruction to.  All are down-sets of H_m for every
        configuration, so all the constraints are static and sound."""
        full = self.full
        singles = list(range(1, full + 1))
        out = [(S,) for S in singles]
        if self.gen_order == 'mod':
            # only the pairwise JOINS B_j u B_k of the m coordinate down-sets --
            # exactly the family Lemma lem:Hmodular forces to have cut 3
            coords = [1 << j for j in range(self.m)]
            out += [(a, b) for a, b in combinations(coords, 2)]
        elif self.gen_order >= 2:
            for S1, S2 in combinations(singles, 2):
                if S1 & S2 == S1 or S1 & S2 == S2:
                    continue                     # comparable: up(S1) u up(S2)
                out.append((S1, S2))             # is already a single generator
        return out

    def _family_constraints(self, G):
        """(N1)/(N2) for the down-set B_G.

        tail_a in U_G  <->  OR_S in(a,S).   head_a = T_a \\ cv_a, so
        head_a in U_G  <->  OR_{S : S cap cv_a = empty} in(a,S).
        Because U_G is up-closed and head subseteq tail, no arc can ENTER B_G:
        it is a down-set unconditionally, for every configuration."""
        m, n = self.m, self.n
        cl = self.clauses
        adj = lambda i, k: (i - k) % m in (1, m - 1)
        tin, hin, lev = [], [], []
        for a in range(n):
            ts = [self.inv(a, S) for S in G]
            hs = [self.inv(a, S) for S in G if not (S & self.cvs[a])]
            vt = self._or_var(('tin', G, a), ts)
            vh = self._or_var(('hin', G, a), hs)
            vl = self.pool.id(('lev', G, a))     # arc a leaves B_G
            cl.append([-vl, vt]); cl.append([-vl, -vh])
            cl.append([vl, -vt, vh])
            tin.append(vt); hin.append(vh); lev.append(vl)
        ne = self._or_var(('ne', G), tin + hin)          # B_G nonempty
        pr = self._or_var(('pr', G), [-x for x in tin] + [-x for x in hin])
        relax = [-ne, -pr]
        self._guarded_atleast(lev, 3, relax)
        if not self.chords:
            return                          # negative control: (A) only
        holes = [a for a in range(n) if self.labels[a] is not None]
        for i, k in combinations(holes, 2):
            if adj(self.labels[i], self.labels[k]):
                continue
            self._guarded_atleast(lev, 4, relax + [-lev[i], -lev[k]])

    def _or_var(self, key, lits):
        v = self.pool.id(key)
        if not lits:
            self.clauses.append([-v])
            return v
        for x in lits:
            self.clauses.append([-x, v])
        self.clauses.append([-v] + list(lits))
        return v

    def _guarded_atleast(self, lits, bound, relax):
        """Encode  (AND of the negations of `relax`) -> sum(lits) >= bound.

        Standard relaxation trick: add `bound` copies of each relaxation
        literal, so that if any of them is true the cardinality constraint is
        satisfied for free.  CardEnc's auxiliary variables are fresh on every
        call (shared IDPool), so no auxiliary variable is ever reused between
        two different constraints."""
        pad = []
        for r in relax:
            pad.extend([r] * bound)
        allits = list(lits) + pad
        if len(allits) < bound:
            self.clauses.append([r for r in relax])
            return
        enc = CardEnc.atleast(lits=allits, bound=bound, vpool=self.pool,
                              encoding=EncType.seqcounter)
        self.clauses.extend(enc.clauses)

    # -- eq(a,P): the tail of arc a is EXACTLY the profile P ------------------
    def eq(self, a, P):
        return self.pool.id(('eq', a, P))

    def _build_eq(self):
        """Definitional clauses for eq(a,P), over the FIXED universe 2^{Z_m}."""
        if getattr(self, '_eq_done', False):
            return
        self._eq_done = True
        m, n, full = self.m, self.n, self.full
        cl = self.clauses
        for a in range(n):
            for P in range(full + 1):
                v = self.eq(a, P)
                body = []
                for j in range(m):
                    lit = self.t(a, j) if (P >> j) & 1 else -self.t(a, j)
                    cl.append([-v, lit])
                    body.append(-lit)
                cl.append([v] + body)

    def downset_clauses(self, F, chord=None):
        """A STATIC, model-independent constraint: the instance, at the fixed
        family F subseteq 2^{Z_m}, of the universally true statement

           for every F: if {P in R : P in F} is a nontrivial down-set of H_m
                        then its cut has >= 3 arcs  (and >= 4 if it carries two
                        non-adjacent hole arcs).

        F indexes a subset of the FIXED profile universe, exactly as S indexes
        (N1)/(N2); it is not a set of vertices of some model, and nothing about
        it refers to the assignment that produced it.  So adding it can never
        exclude a P_m-feasible configuration."""
        self._build_eq()
        n = self.n
        cl = self.clauses
        key = (tuple(sorted(F)), chord)
        inT, inH = [], []
        for a in range(n):
            # tail in F
            vt = self.pool.id(('inT', key, a))
            terms = [self.eq(a, P) for P in F]
            for x in terms:
                cl.append([-x, vt])
            cl.append([-vt] + terms)
            # head in F  <->  tail in {P : P \ cv_a in F}
            vh = self.pool.id(('inH', key, a))
            th = [self.eq(a, P) for P in range(self.full + 1)
                  if (P & ~self.cvs[a]) in F]
            for x in th:
                cl.append([-x, vh])
            cl.append([-vh] + th)
            inT.append(vt)
            inH.append(vh)
        ent, lev = [], []
        for a in range(n):
            e = self.pool.id(('ent', key, a))     # arc ENTERS  -> not a down-set
            cl.append([-e, inH[a]]); cl.append([-e, -inT[a]])
            cl.append([e, -inH[a], inT[a]])
            l = self.pool.id(('lev', key, a))     # arc LEAVES  -> counts in cut
            cl.append([-l, inT[a]]); cl.append([-l, -inH[a]])
            cl.append([l, -inT[a], inH[a]])
            ent.append(e); lev.append(l)
        ne = self.pool.id(('ne', key))            # B nonempty
        for a in range(n):
            cl.append([-inT[a], ne]); cl.append([-inH[a], ne])
        cl.append([-ne] + inT + inH)
        pr = self.pool.id(('pr', key))            # B proper
        for a in range(n):
            cl.append([inT[a], pr]); cl.append([inH[a], pr])
        cl.append([-pr] + [-x for x in inT] + [-x for x in inH])
        relax = [e for e in ent] + [-ne, -pr]
        if chord is None:
            self._guarded_atleast(lev, 3, relax)
        else:
            i, k = chord
            self._guarded_atleast(lev, 4, relax + [-lev[i], -lev[k]])

    def solve(self, verbose=False, max_models=2000000, time_budget=None):
        """Returns ('FEASIBLE', config) or ('INFEASIBLE', stats) or
        ('BUDGET', stats)."""
        S = Cadical153() if self.solver_name == 'cd' else Glucose3()
        pushed = 0
        while pushed < len(self.clauses):
            S.add_clause(self.clauses[pushed]); pushed += 1
        tvars = [self.t(a, j) for a in range(self.n) for j in range(self.m)]
        nmod = 0
        learned = set()
        t0 = time.time()
        while True:
            if time_budget and time.time() - t0 > time_budget:
                S.delete()
                return 'BUDGET', {'models': nmod, 'learned': len(learned)}
            if nmod >= max_models:
                S.delete()
                return 'BUDGET', {'models': nmod, 'learned': len(learned)}
            if not S.solve():
                S.delete()
                return 'INFEASIBLE', {'models': nmod, 'learned': len(learned)}
            model = set(l for l in S.get_model() if l > 0)
            nmod += 1
            tails = [sum(1 << j for j in range(self.m)
                         if self.t(a, j) in model) for a in range(self.n)]
            arcs = [(tails[a], tails[a] & ~self.cvs[a], self.labels[a])
                    for a in range(self.n)]
            cfg = Config(self.m, arcs)
            ok, info = cfg.full_check(want_witness=True)
            if ok:
                S.delete()
                return 'FEASIBLE', (arcs, info, nmod)
            F, chord = self._violation_family(cfg, info)
            if F is None:
                # exact checker gave no reusable down-set: fall back to blocking
                # this one complete assignment (still sound: it was refuted).
                S.add_clause([-v if v in model else v for v in tvars])
                continue
            k2 = (tuple(sorted(F)), chord)
            if k2 in learned:
                S.add_clause([-v if v in model else v for v in tvars])
                continue
            learned.add(k2)
            before = len(self.clauses)
            self.downset_clauses(F, chord)
            for c in self.clauses[before:]:
                S.add_clause(c)

    def _violation_family(self, cfg, info):
        """Turn the exact checker's failure into a family F subseteq 2^{Z_m}."""
        if info.get('reason') == 'disconnected':
            return None, None
        R = cfg.profiles()
        if info.get('reason') == 'tau':
            mask = info['mask']
            return frozenset(R[i] for i in range(len(R))
                             if (mask >> i) & 1), None
        if info.get('reason') == 'chord':
            mask, i, k = info['chord']
            return (frozenset(R[t] for t in range(len(R)) if (mask >> t) & 1),
                    (i, k))
        return None, None


def decide(m, solver_name='g3', verbose=True, time_budget=None, log=None):
    parts = dedup_partitions(m)
    t0 = time.time()
    total_models = 0
    out = []
    for pi, blocks in enumerate(parts):
        inst = PmInstance(m, blocks, solver_name=solver_name)
        st, info = inst.solve(time_budget=time_budget)
        if st == 'FEASIBLE':
            arcs, chk, nm = info
            total_models += nm
            msg = (f"P_{m} FEASIBLE  partition {[bin(b) for b in blocks]} "
                   f"tau={chk['tau']} V={chk['V']}")
            print(msg, flush=True)
            print('   ' + fmt_arcs(m, arcs), flush=True)
            return 'FEASIBLE', (blocks, arcs, chk)
        if st == 'BUDGET':
            print(f"P_{m} partition {pi} BUDGET EXHAUSTED "
                  f"(models={info['models']}) -- verdict incomplete", flush=True)
            return 'BUDGET', (blocks, info)
        total_models += info['models']
        if verbose and (pi % 25 == 0 or pi == len(parts) - 1):
            m_ = (f"  [{pi+1}/{len(parts)}] partitions done, "
                  f"exact-checked models so far = {total_models}, "
                  f"t={time.time()-t0:.1f}s")
            print(m_, flush=True)
            if log:
                log.write(m_ + '\n'); log.flush()
    dt = time.time() - t0
    print(f"P_{m}: INFEASIBLE  ({len(parts)} D_{m}-inequivalent g-partitions, "
          f"{total_models} complete assignments passed the static necessary "
          f"conditions and were each refuted by exact check, {dt:.1f}s)",
          flush=True)
    return 'INFEASIBLE', {'partitions': len(parts), 'models': total_models,
                          'seconds': dt}


def fmt_arcs(m, arcs):
    return ' '.join(f"{'e' if lab is not None else 'g'}"
                    f"{lab if lab is not None else ''}:"
                    f"{t:0{m}b}->{h:0{m}b}" for (t, h, lab) in arcs)


if __name__ == '__main__':
    for m in [int(x) for x in sys.argv[1:]]:
        decide(m)

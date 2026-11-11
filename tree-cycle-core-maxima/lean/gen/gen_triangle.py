"""Generate Lean instance files for the triangle market M_q (tree-cycle paper, Sec. 3)."""
import itertools, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def build(q):
    labels = ['L0']
    for s in range(1, q + 1):
        labels += [f'O{s}', f'L{s}', f'R{s}']
    idx = {l: i for i, l in enumerate(labels)}
    m = len(labels)
    A = [[F(0)] * m for _ in range(m)]
    B = [[F(0)] * m for _ in range(m)]
    C = [[F(0)] * m for _ in range(m)]
    for s in range(0, q + 1):
        C[idx[f'L{s}']][idx[f'L{s}']] = F(1)
    for s in range(1, q + 1):
        C[idx[f'R{s}']][idx[f'R{s}']] = F(1)
        A[idx[f'O{s}']][idx[f'O{s}']] = F(2)
        B[idx[f'O{s}']][idx[f'O{s}']] = F(2)
        A[idx[f'O{s}']][idx[f'R{s}']] = F(2)
        B[idx[f'O{s}']][idx[f'L{s}']] = F(2)
        C[idx[f'R{s}']][idx[f'L{s}']] = F(1)
        C[idx[f'L{s-1}']][idx[f'O{s}']] = F(1)
    return labels, idx, m, A, B, C

def worth(A, B, C, t):
    a, b, c = t
    return A[a][b] + B[a][c] + C[b][c]

def alloc(q, idx, m, al, l0, d, r, e, f, h):
    # p[(sector,label)]
    p = {}
    l = [l0]
    o = [None]
    for s in range(1, q + 1):
        o.append(l[s - 1] + e[s])
        l.append(l[s - 1] + al + d[s] + r[s] + e[s] + f[s])
    for s in range(0, q + 1):
        j = idx[f'L{s}']
        p[(0, j)] = al; p[(1, j)] = 1 - al - l[s]; p[(2, j)] = l[s]
    for s in range(1, q + 1):
        j = idx[f'R{s}']
        p[(0, j)] = al; p[(1, j)] = 1 - al - r[s]; p[(2, j)] = r[s]
        j = idx[f'O{s}']
        p[(0, j)] = 4 - d[s] - o[s]; p[(1, j)] = d[s]; p[(2, j)] = o[s]
    assert abs((q + 1) * al + l0 + sum(d[1:]) + sum(r[1:]) + sum(e[1:]) + sum(f[1:]) + h - 1) == 0
    assert 1 - al - l[q] == h
    return p

def lean_tab(m, p):
    rows = []
    for j in range(m):
        rows.append('![' + ', '.join(fr(p[(a, j)]) for a in range(3)) + ']')
    return '![' + ', '.join(rows) + ']'

def fr(x):
    x = F(x)
    if x.denominator == 1:
        return f'{x.numerator}'
    return f'{x.numerator}/{x.denominator}'

def mat(M):
    return '![' + ', '.join('![' + ', '.join(fr(x) for x in row) + ']' for row in M) + ']'

def main(q):
    labels, idx, m, A, B, C = build(q)
    T = 6 * q + 1
    tau = F(1, 3 * (q + 1))
    zero = [F(0)] * (q + 1)
    # phi, psi
    phi = {}; psi = {}
    for s in range(0, q + 1):
        j = idx[f'L{s}']
        for a, val in enumerate([tau, 1 - (3 * s + 2) * tau, (3 * s + 1) * tau]): phi[(a, j)] = val
        for a, val in enumerate([0, 0, 1]): psi[(a, j)] = F(val)
    for s in range(1, q + 1):
        j = idx[f'R{s}']
        for a, val in enumerate([tau, 1 - 2 * tau, tau]): phi[(a, j)] = val
        for a, val in enumerate([0, 1, 0]): psi[(a, j)] = F(val)
        j = idx[f'O{s}']
        for a, val in enumerate([4 - (3 * s - 1) * tau, tau, (3 * s - 2) * tau]): phi[(a, j)] = val
        for a, val in enumerate([3, 0, 1]): psi[(a, j)] = F(val)
    teams = list(itertools.product(range(m), repeat=3))
    pos = [(t, worth(A, B, C, t)) for t in teams if worth(A, B, C, t) > 0]
    for pv in (phi, psi):
        assert all(pv[(0, t[0])] + pv[(1, t[1])] + pv[(2, t[2])] >= w for t, w in pos)
        assert sum(pv.values()) == T
    # vertices
    def vec(k, s=None):
        v = [F(0)] * (q + 1)
        return v
    verts = {}
    verts['alpha'] = alloc(q, idx, m, F(1, q + 1), F(0), zero, zero, zero, zero, F(0))
    verts['h'] = alloc(q, idx, m, F(0), F(0), zero, zero, zero, zero, F(1))
    verts['l0'] = alloc(q, idx, m, F(0), F(1), zero, zero, zero, zero, F(0))
    for s in range(1, q + 1):
        d = list(zero); d[s] = F(1)
        verts[f'd{s}'] = alloc(q, idx, m, F(0), F(0), d, zero, zero, zero, F(0))
        r = list(zero); r[s] = F(1)
        verts[f'r{s}'] = alloc(q, idx, m, F(0), F(0), zero, r, zero, zero, F(0))
    for k, pv in verts.items():
        assert all(pv[(0, t[0])] + pv[(1, t[1])] + pv[(2, t[2])] >= w for t, w in pos), k
        assert all(x >= 0 for x in pv.values()), k
        assert sum(pv.values()) == T, k
    # core maxima claimed
    H = {}
    for j, l in enumerate(labels):
        H[(0, j)] = F(4) if l.startswith('O') else F(1, q + 1)
        H[(1, j)] = F(1); H[(2, j)] = F(1)
    wit = {}
    for i in H:
        best = [k for k, pv in verts.items() if pv[i] == H[i]]
        assert best, i
        wit[i] = best[0]
    # pstar
    th = F(1, 2 * q + 3)
    dd = [F(0)] + [th] * q
    pstar = alloc(q, idx, m, th / (q + 1), th, dd, dd, zero, zero, th)
    assert all(pstar[(0, t[0])] + pstar[(1, t[1])] + pstar[(2, t[2])] >= w for t, w in pos)
    assert all(pstar[i] >= th * H[i] for i in H) and min(pstar[i] / H[i] for i in H) == th
    # matching P_q and unmatched U_q
    Pq = []
    for s in range(1, q + 1):
        Pq.append((idx[f'O{s}'], idx[f'R{s}'], idx[f'L{s}']))
        Pq.append((idx[f'L{s-1}'], idx[f'L{s-1}'], idx[f'O{s}']))
    assert sum(worth(A, B, C, t) for t in Pq) == T - 1
    used = set()
    for t in Pq:
        for a in range(3): used.add((a, t[a]))
    U = [i for i in sorted(H) if i not in used]
    assert len(U) == 3 * q + 3 and sum(H[i] for i in U) == 2 * q + 3

    # LP certificates for upper bounds p_i <= H_i : use scipy to find needed teams
    players = [(a, j) for a in range(3) for j in range(m)]
    pidx = {pl: k for k, pl in enumerate(players)}
    n = len(players)
    A_ub = []; b_ub = []
    for t, w in pos:
        row = [0.0] * n
        for a in range(3): row[pidx[(a, t[a])]] -= 1
        A_ub.append(row); b_ub.append(-float(w))
    A_eq = [[1.0] * n]; b_eq = [float(T)]
    need = {}
    for i in players:
        c = [0.0] * n; c[pidx[i]] = -1.0
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n, method='highs')
        assert res.status == 0 and abs(-res.fun - float(H[i])) < 1e-9, (i, res.fun)
        du = res.ineqlin.marginals
        nt = [pos[k][0] for k in range(len(pos)) if abs(du[k]) > 1e-9]
        dl = res.lower.marginals
        nn = [players[k] for k in range(n) if abs(dl[k]) > 1e-9]
        need[i] = (nt, nn)

    out = []
    w = out.append
    ns = f'TriMarket.TriangleQ{q}'
    w('import TreeCycle.TriMarket\n')
    w(f'/-!\n# The triangle market `M_q` for `q = {q}` ({3*m} players, {m} labels)\n')
    w('Generated from Table `tab:entries` of the tree–cycle paper. Labels (index: name):')
    w('  ' + ', '.join(f'{k}: {l}' for k, l in enumerate(labels)) + '.')
    w('Sectors `0, 1, 2` here are sectors `1, 2, 3` (players `a_t, b_t, c_t`) in the paper.\n-/\n')
    w(f'namespace {ns}\n\nopen Finset TriMarket LexCore\n')
    w(f'/-- The market `M_{q}`. -/')
    w(f'def M : Market (Fin {m}) where\n  A := fun t u => ({mat(A)} : Fin {m} → Fin {m} → ℚ) t u\n'
      f'  B := fun t v => ({mat(B)} : Fin {m} → Fin {m} → ℚ) t v\n'
      f'  C := fun u v => ({mat(C)} : Fin {m} → Fin {m} → ℚ) u v\n')
    def tabdef(name, doc, p):
        w(f'/-- {doc} -/')
        w(f'def {name} : Player (Fin {m}) → ℚ := fun i => ({lean_tab(m, p)} : Fin {m} → Fin 3 → ℚ) i.2 i.1\n')
    tabdef('phi', 'The allocation `φ` of (`eq:witnesses`).', phi)
    tabdef('psi', 'The allocation `ψ` of (`eq:witnesses`).', psi)
    tabdef('pstar', f'The `1/(2q+3)`-protected allocation of Proposition `prop:rho-triangle`.', pstar)
    tabdef('H', 'The core maxima (`eq:ideals`).', H)
    for k, pv in verts.items():
        tabdef(f'vert_{k}', f'Simplex vertex `{k} = 1` (Proposition `prop:simplex`).', pv)
    diag = ', '.join(f'({j}, {j}, {j})' for j in range(m))
    w(f'/-- The diagonal matching. -/\ndef diag : Finset (Team (Fin {m})) := {{{diag}}}\n')
    w(f'/-- The matching `P_q = {{N_s, E_s}}` (`N_s = (O_s,R_s,L_s)`, `E_s = (L_(s-1),L_(s-1),O_s)`). -/')
    w(f'def Pq : Finset (Team (Fin {m})) := {{{", ".join(str(t).replace(" ", "") .replace(",", ", ") for t in Pq)}}}\n')
    w('lemma diag_matching : IsMatching diag := by unfold IsMatching diag; decide +kernel')
    w('lemma Pq_matching : IsMatching Pq := by unfold IsMatching Pq; decide +kernel\n')
    w(f'lemma diag_worth : ∑ t ∈ diag, M.worth t = {T} := by decide +kernel')
    w(f'lemma Pq_worth : ∑ t ∈ Pq, M.worth t = {T-1} := by decide +kernel\n')
    w('lemma phi_covers : M.Covers phi := ⟨by decide +kernel, by decide +kernel⟩')
    w(f'lemma phi_total : ∑ i, phi i = {T} := by decide +kernel\n')
    w(f'/-- **Lemma `lem:triangle`.** `T = 6q+1 = {T}`, the diagonal matching is optimal. -/')
    w(f'theorem T_eq : M.v univ = {T} := (v_univ_eq_of_cover M phi_covers diag_matching phi_total diag_worth).1\n')
    w('theorem phi_mem : phi ∈ M.core := (v_univ_eq_of_cover M phi_covers diag_matching phi_total diag_worth).2\n')
    for name in ['psi', 'pstar'] + [f'vert_{k}' for k in verts]:
        w(f'theorem {name}_mem : {name} ∈ M.core :=\n  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)\n')
    w(f'/-- Every coordinate of `φ` is at least `τ = 1/(3(q+1)) = {fr(tau)}`. -/')
    w(f'theorem phi_ge : ∀ i, ({fr(tau)} : ℚ) ≤ phi i := by decide +kernel\n')
    w('/-- Every team has worth at most 5. -/')
    w('theorem worth_le_five : ∀ t, M.worth t ≤ 5 := by decide +kernel\n')
    # explicit total
    def P(i):
        return f'p ({i[0]}, {i[1]})'
    tot = ' + '.join(P((a, j)) for a in range(3) for j in range(m))
    w(f'lemma total_expl (p : Player (Fin {m}) → ℚ) : ∑ i, p i = {tot} := by')
    w('  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]; ring\n')
    w(f'lemma team_le {{p : Player (Fin {m}) → ℚ}} (hp : p ∈ M.core) (t : Team (Fin {m})) {{c : ℚ}}')
    w('    (hc : c ≤ M.worth t) : c ≤ pay p t := le_trans hc (((mem_core_iff M p).mp hp).1.2 t)\n')
    w(f'lemma nonneg {{p : Player (Fin {m}) → ℚ}} (hp : p ∈ M.core) (i : Player (Fin {m})) : 0 ≤ p i :=')
    w('  ((mem_core_iff M p).mp hp).1.1 i\n')
    w(f'lemma total {{p : Player (Fin {m}) → ℚ}} (hp : p ∈ M.core) : {tot} = {T} := by')
    w('  rw [← total_expl, ((mem_core_iff M p).mp hp).2, T_eq]\n')
    # upper bounds
    for i in players:
        nt, nn = need[i]
        w(f'lemma ub_{i[0]}_{i[1]} {{p : Player (Fin {m}) → ℚ}} (hp : p ∈ M.core) : {P(i)} ≤ {fr(H[i])} := by')
        w('  have htot := total hp')
        for k, t in enumerate(nt):
            wt = worth(A, B, C, t)
            w(f'  have t{k} : ({fr(wt)} : ℚ) ≤ {P((0,t[0]))} + {P((1,t[1]))} + {P((2,t[2]))} := team_le hp ({t[0]}, {t[1]}, {t[2]}) (by decide +kernel)')
        hn = ', '.join(f'nonneg hp ({a}, {j})' for (a, j) in nn)
        w(f'  linarith [{hn}]\n')
    w('/-- **Core maxima** (`eq:ideals`): `H i` is the core maximum of every player `i`. -/')
    w('theorem core_max : ∀ i, IsCoreMax M i (H i) := by')
    w('  rintro ⟨a, j⟩')
    w('  refine ⟨?_, fun p hp => ?_⟩')
    w('  · fin_cases a <;> fin_cases j')
    for a in range(3):
        for j in range(m):
            w(f'    · exact ⟨vert_{wit[(a,j)]}, vert_{wit[(a,j)]}_mem, by decide +kernel⟩')
    w('  · fin_cases a <;> fin_cases j')
    for a in range(3):
        for j in range(m):
            w(f'    · exact ub_{a}_{j} hp')
    w('')
    # pinned leximin payoff
    Ustr = ' + '.join(P(i) for i in U)
    w(f'/-- The unmatched players of `P_q` receive at most the shortfall `1`. -/')
    w(f'lemma unmatched {{p : Player (Fin {m}) → ℚ}} (hp : p ∈ M.core) : {Ustr} ≤ 1 := by')
    w('  have htot := total hp')
    for k, t in enumerate(Pq):
        wt = worth(A, B, C, t)
        w(f'  have t{k} : ({fr(wt)} : ℚ) ≤ {P((0,t[0]))} + {P((1,t[1]))} + {P((2,t[2]))} := team_le hp ({t[0]}, {t[1]}, {t[2]}) (by decide +kernel)')
    w('  linarith\n')
    cl0 = (2, idx['L0'])
    w(f'/-- **Proposition `prop:target`.** The player `c_(L_0)` has core maximum `1` and leximin')
    w(f'payoff `1/(3(q+1)) = {fr(tau)}` (for the leximin core allocation `x`). -/')
    w(f'theorem target : IsCoreMax M {cl0} 1 ∧')
    w(f'    ∀ x, IsLeximin M.core x → x {cl0} = {fr(tau)} := by')
    w(f'  refine ⟨core_max {cl0}, fun x hx => ?_⟩')
    w('  have hmin := fun i => hx.min_ge phi_mem phi_ge i')
    w('  have hU := unmatched hx.1')
    others = [i for i in U if i != cl0]
    w(f'  have := hmin {cl0}')
    w(f'  linarith [{", ".join(f"hmin {i}".replace("(", "(").replace(" ", " ") for i in others)}]\n')
    # rho
    w(f'/-- **Proposition `prop:rho-triangle`** for `q = {q}`: the best protection level is')
    w(f'`ρ(M_q) = 1/(2q+3) = {fr(th)}`; it is attained by `pstar`, which is positive. -/')
    w(f'theorem rho_eq : (pstar ∈ M.core ∧ Protected H ({fr(th)}) pstar ∧ ∀ i, 0 < pstar i) ∧')
    w(f'    ∀ θ p, p ∈ M.core → Protected H θ p → θ ≤ {fr(th)} := by')
    w('  refine ⟨⟨pstar_mem, by unfold Protected; decide +kernel, by decide +kernel⟩, fun θ p hp hprot => ?_⟩')
    w('  have hU := unmatched hp')
    for k, i in enumerate(U):
        w(f'  have u{k} : θ * ({fr(H[i])}) ≤ {P(i)} := hprot {i}')
    w('  linarith\n')
    w(f'end {ns}\n')
    return '\n'.join(out)

if __name__ == '__main__':
    q = int(sys.argv[1])
    print(main(q))

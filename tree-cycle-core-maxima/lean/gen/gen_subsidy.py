"""Generate Lean instance files for the subsidy family M^l (tree-cycle paper, Sec. 6.4)."""
import itertools, sys
from fractions import Fraction as F

def fr(x):
    x = F(x)
    return f'{x.numerator}' if x.denominator == 1 else f'{x.numerator}/{x.denominator}'

def mat(M):
    return '![' + ', '.join('![' + ', '.join(fr(x) for x in row) + ']' for row in M) + ']'

def main(l):
    m = 2 * l + 1
    A = [[F(int(i == j)) for j in range(m)] for i in range(m)]
    B = [[F(int(i == j)) for j in range(m)] for i in range(m)]
    C = [[F(int(i == j)) for j in range(m)] for i in range(m)]
    special = [(0, l, 2 * l)] + [(s, l + s, s - 1) for s in range(1, l)]
    for (j1, j2, j3) in special:
        A[j1][j2] = F(2); B[j1][j3] = F(1); C[j2][j3] = F(2)
    T = 3 * m
    def worth(t):
        return A[t[0]][t[1]] + B[t[0]][t[2]] + C[t[1]][t[2]]
    teams = list(itertools.product(range(m), repeat=3))
    def covers(x):
        return all(x[(0, t[0])] + x[(1, t[1])] + x[(2, t[2])] >= worth(t) for t in teams)
    # colouring witnesses (eq:colorwitness)
    def colour(r, a0):
        kappa = {r: a0}
        frontier = [r]
        used = set()
        while frontier:
            j = frontier.pop()
            for k, e in enumerate(special):
                if k in used or j not in e:
                    continue
                used.add(k)
                for sec, lab in enumerate(e):
                    if lab != j:
                        assert lab not in kappa
                        kappa[lab] = sec
                        frontier.append(lab)
        assert len(kappa) == m
        return {(a, j): F(int(a == a0)) + 2 * F(int(kappa[j] == a)) for a in range(3) for j in range(m)}
    wits = {}
    for r in range(m):
        for a0 in range(3):
            x = colour(r, a0)
            assert covers(x) and sum(x.values()) == T and x[(a0, r)] == 3 and min(x.values()) >= 0
            wits[(a0, r)] = x
    ystar = {(a, j): F(1) + (2 if (a == 0 and any(e[0] == j for e in special)) else 0)
             for a in range(3) for j in range(m)}
    assert covers(ystar) and sum(ystar.values()) == T + 2 * l
    out = []
    w = out.append
    ns = f'TriMarket.SubsidyL{l}'
    w('import TreeCycle.TriMarket\n')
    w(f'/-!\n# The subsidy family `M^ℓ` for `ℓ = {l}` ({3*m} players, labels `0..{2*l}`)\n')
    w('Proposition `prop:family` of the tree–cycle paper: identity matrices plus, for each')
    w('special team `(j₁,j₂,j₃)`, the entries `A(j₁,j₂) = 2`, `B(j₁,j₃) = 1`, `C(j₂,j₃) = 2`.')
    w(f'Special teams: {special}. Sectors `0,1,2` here are sectors `1,2,3` in the paper.\n-/\n')
    w(f'namespace {ns}\n\nopen Finset TriMarket\n')
    w(f'/-- The market `M^{l}`. -/')
    w(f'def M : Market (Fin {m}) where\n  A := fun t u => ({mat(A)} : Fin {m} → Fin {m} → ℚ) t u\n'
      f'  B := fun t v => ({mat(B)} : Fin {m} → Fin {m} → ℚ) t v\n'
      f'  C := fun u v => ({mat(C)} : Fin {m} → Fin {m} → ℚ) u v\n')
    def tab(p):
        return '![' + ', '.join('![' + ', '.join(fr(p[(a, j)]) for a in range(3)) + ']' for j in range(m)) + ']'
    # witnesses as a function of (sector, label)
    w('/-- The colouring witnesses `x^(r,a₀)` of (`eq:colorwitness`), indexed by the player')
    w('`(a₀, r)` they pay `3`. -/')
    w(f'def wit : Player (Fin {m}) → Player (Fin {m}) → ℚ := fun i k =>')
    w(f'  (![' + ', '.join('![' + ', '.join(tab(wits[(a0, r)]) for r in range(m)) + ']' for a0 in range(3))
      + f'] : Fin 3 → Fin {m} → Fin {m} → Fin 3 → ℚ) i.1 i.2 k.2 k.1\n')
    w('/-- The protected allocation of least total (1 to everybody, 3 to the sector-1 player of')
    w('each special team). -/')
    w(f'def ystar : Player (Fin {m}) → ℚ := fun i => ({tab(ystar)} : Fin {m} → Fin 3 → ℚ) i.2 i.1\n')
    diag = ', '.join(f'({j}, {j}, {j})' for j in range(m))
    w(f'def diag : Finset (Team (Fin {m})) := {{{diag}}}\n')
    w(f'/-- The matching formed by the special teams. -/')
    w(f'def Psp : Finset (Team (Fin {m})) := {{{", ".join(f"({a}, {b}, {c})" for a, b, c in special)}}}\n')
    w('lemma diag_matching : IsMatching diag := by unfold IsMatching diag; decide +kernel')
    w('lemma Psp_matching : IsMatching Psp := by unfold IsMatching Psp; decide +kernel')
    w(f'lemma diag_worth : ∑ t ∈ diag, M.worth t = {T} := by decide +kernel')
    w(f'lemma Psp_worth : ∑ t ∈ Psp, M.worth t = {5*l} := by decide +kernel\n')
    w('lemma wit_covers : ∀ i, M.Covers (wit i) := by')
    w('  intro i; exact ⟨by revert i; decide +kernel, by revert i; decide +kernel⟩')
    w(f'lemma wit_total : ∀ i, ∑ k, wit i k = {T} := by decide +kernel')
    w(f'lemma wit_pays : ∀ i, wit i i = 3 := by decide +kernel\n')
    w(f'/-- `T = 3(2ℓ+1) = {T}`. -/')
    w(f'theorem T_eq : M.v univ = {T} :=')
    w('  (v_univ_eq_of_cover M (wit_covers (0, 0)) diag_matching (wit_total (0, 0)) diag_worth).1\n')
    w('theorem wit_mem (i : Player (Fin ' + str(m) + ')) : wit i ∈ M.core := mem_core_of_cover M T_eq (wit_covers i) (wit_total i)\n')
    P = lambda i: f'p ({i[0]}, {i[1]})'
    tot = ' + '.join(P((a, j)) for a in range(3) for j in range(m))
    w(f'lemma total_expl (p : Player (Fin {m}) → ℚ) : ∑ i, p i = {tot} := by')
    w('  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]; ring\n')
    w(f'/-- Every player has core maximum `3`. -/')
    w(f'theorem core_max (i : Player (Fin {m})) : IsCoreMax M i 3 := by')
    w('  refine ⟨⟨wit i, wit_mem i, wit_pays i⟩, fun p hp => ?_⟩')
    w('  obtain ⟨⟨hnn, hcov⟩, htot⟩ := (mem_core_iff M p).mp hp')
    w('  rw [T_eq, total_expl] at htot')
    for j in range(m):
        w(f'  have d{j} : (3 : ℚ) ≤ p (0, {j}) + p (1, {j}) + p (2, {j}) := le_trans (by decide +kernel) (hcov ({j}, {j}, {j}))')
    w('  rcases i with ⟨a, j⟩')
    w('  fin_cases a <;> fin_cases j <;> simp <;>')
    nn = ', '.join(f'hnn ({a}, {j})' for a in range(3) for j in range(m))
    w(f'    linarith [{nn}]\n')
    w('/-- The floors `H_i/3 = 1` and coverage of every team. -/')
    w(f'def Feasible (y : Player (Fin {m}) → ℚ) : Prop := (∀ i, 3 / 3 ≤ y i) ∧ ∀ t, M.worth t ≤ pay y t\n')
    w(f'/-- **Proposition `prop:family`.** The protected subsidy is `s(M^ℓ) = 2ℓ = {2*l}`:')
    w('the minimum of `y(N) - T` over vectors with `y_i ≥ H_i/3` covering every team. -/')
    w(f'theorem subsidy : (Feasible ystar ∧ ∑ i, ystar i - M.v univ = {2*l}) ∧')
    w(f'    ∀ y, Feasible y → {2*l} ≤ ∑ i, y i - M.v univ := by')
    w('  refine ⟨⟨⟨by decide +kernel, by decide +kernel⟩, by rw [T_eq]; decide +kernel⟩, fun y hy => ?_⟩')
    w('  obtain ⟨hfl, hcov⟩ := hy')
    w('  rw [T_eq, total_expl]')
    for k, (a, b, c) in enumerate(special):
        w(f'  have s{k} : (5 : ℚ) ≤ y (0, {a}) + y (1, {b}) + y (2, {c}) := le_trans (by decide +kernel) (hcov ({a}, {b}, {c}))')
    inspec = set()
    for (a, b, c) in special:
        inspec |= {(0, a), (1, b), (2, c)}
    others = [(a, j) for a in range(3) for j in range(m) if (a, j) not in inspec]
    fl = ', '.join(f'hfl ({a}, {j})' for (a, j) in others)
    w(f'  linarith [{fl}]\n')
    w(f'/-- **Theorem `thm:integral`, equality case.** For the matching of special teams,')
    w(f'`k = ℓ+1` labels per sector are unmatched and `ω(M^ℓ,P) = w(P) + (1/3)∑_U H_i - T = {2*l}`. -/')
    w(f'theorem omega_eq : ∑ t ∈ Psp, M.worth t + (1/3) * ∑ _i ∈ univ \\ Psp.biUnion members, (3 : ℚ)')
    w(f'    - M.v univ = {2*l} ∧ (univ \\ Psp.biUnion members).card = 3 * {l + 1} := by')
    w('  rw [T_eq, Psp_worth]; constructor <;> decide +kernel\n')
    if l == 1:
        w('/-- **Remark `rem:fractional`.** Weight `1/2` on the three diagonal teams and the special')
        w('team: `W = 7`, `S = Σ ν_i H_i = 9`, `W + S/3 - T = 1`, and every player is covered at most')
        w('once (`μ_i ≤ 1`). -/')
        w('def lam : Team (Fin 3) → ℚ := fun t => if t ∈ diag ∨ t = (0, 1, 2) then 1/2 else 0')
        w('def mu : Player (Fin 3) → ℚ := fun i => ∑ t, if i ∈ members t then lam t else 0')
        w('theorem fractional : (∀ i, mu i ≤ 1) ∧ ∑ t, lam t * M.worth t = 7 ∧')
        w('    ∑ i, (1 - mu i) * 3 = 9 ∧ ∑ t, lam t * M.worth t + (∑ i, (1 - mu i) * 3) / 3 - M.v univ = 1 := by')
        w('  rw [T_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel\n')
    w(f'end {ns}\n')
    return '\n'.join(out)

if __name__ == '__main__':
    print(main(int(sys.argv[1])))

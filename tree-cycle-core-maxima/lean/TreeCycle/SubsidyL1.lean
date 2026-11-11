import TreeCycle.TriMarket

/-!
# The subsidy family `M^ℓ` for `ℓ = 1` (9 players, labels `0..2`)

Proposition `prop:family` of the tree–cycle paper: identity matrices plus, for each
special team `(j₁,j₂,j₃)`, the entries `A(j₁,j₂) = 2`, `B(j₁,j₃) = 1`, `C(j₂,j₃) = 2`.
Special teams: [(0, 1, 2)]. Sectors `0,1,2` here are sectors `1,2,3` in the paper.
-/

namespace TriMarket.SubsidyL1

open Finset TriMarket

/-- The market `M^1`. -/
def M : Market (Fin 3) where
  A := fun t u => (![![1, 2, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℚ) t u
  B := fun t v => (![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℚ) t v
  C := fun u v => (![![1, 0, 0], ![0, 1, 2], ![0, 0, 1]] : Fin 3 → Fin 3 → ℚ) u v

/-- The colouring witnesses `x^(r,a₀)` of (`eq:colorwitness`), indexed by the player
`(a₀, r)` they pay `3`. -/
def wit : Player (Fin 3) → Player (Fin 3) → ℚ := fun i k =>
  (![![![![3, 0, 0], ![1, 2, 0], ![1, 0, 2]], ![![3, 0, 0], ![3, 0, 0], ![1, 0, 2]], ![![3, 0, 0], ![1, 2, 0], ![3, 0, 0]]], ![![![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![2, 1, 0], ![0, 3, 0], ![0, 1, 2]], ![![2, 1, 0], ![0, 3, 0], ![0, 3, 0]]], ![![![0, 0, 3], ![0, 2, 1], ![0, 0, 3]], ![![2, 0, 1], ![0, 0, 3], ![0, 0, 3]], ![![2, 0, 1], ![0, 2, 1], ![0, 0, 3]]]] : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ) i.1 i.2 k.2 k.1

/-- The protected allocation of least total (1 to everybody, 3 to the sector-1 player of
each special team). -/
def ystar : Player (Fin 3) → ℚ := fun i => (![![3, 1, 1], ![1, 1, 1], ![1, 1, 1]] : Fin 3 → Fin 3 → ℚ) i.2 i.1

def diag : Finset (Team (Fin 3)) := {(0, 0, 0), (1, 1, 1), (2, 2, 2)}

/-- The matching formed by the special teams. -/
def Psp : Finset (Team (Fin 3)) := {(0, 1, 2)}

lemma diag_matching : IsMatching diag := by unfold IsMatching diag; decide +kernel
lemma Psp_matching : IsMatching Psp := by unfold IsMatching Psp; decide +kernel
lemma diag_worth : ∑ t ∈ diag, M.worth t = 9 := by decide +kernel
lemma Psp_worth : ∑ t ∈ Psp, M.worth t = 5 := by decide +kernel

lemma wit_covers : ∀ i, M.Covers (wit i) := by
  intro i; exact ⟨by revert i; decide +kernel, by revert i; decide +kernel⟩
lemma wit_total : ∀ i, ∑ k, wit i k = 9 := by decide +kernel
lemma wit_pays : ∀ i, wit i i = 3 := by decide +kernel

/-- `T = 3(2ℓ+1) = 9`. -/
theorem T_eq : M.v univ = 9 :=
  (v_univ_eq_of_cover M (wit_covers (0, 0)) diag_matching (wit_total (0, 0)) diag_worth).1

theorem wit_mem (i : Player (Fin 3)) : wit i ∈ M.core := mem_core_of_cover M T_eq (wit_covers i) (wit_total i)

lemma total_expl (p : Player (Fin 3) → ℚ) : ∑ i, p i = p (0, 0) + p (0, 1) + p (0, 2) + p (1, 0) + p (1, 1) + p (1, 2) + p (2, 0) + p (2, 1) + p (2, 2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]; ring

/-- Every player has core maximum `3`. -/
theorem core_max (i : Player (Fin 3)) : IsCoreMax M i 3 := by
  refine ⟨⟨wit i, wit_mem i, wit_pays i⟩, fun p hp => ?_⟩
  obtain ⟨⟨hnn, hcov⟩, htot⟩ := (mem_core_iff M p).mp hp
  rw [T_eq, total_expl] at htot
  have d0 : (3 : ℚ) ≤ p (0, 0) + p (1, 0) + p (2, 0) := le_trans (by decide +kernel) (hcov (0, 0, 0))
  have d1 : (3 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := le_trans (by decide +kernel) (hcov (1, 1, 1))
  have d2 : (3 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := le_trans (by decide +kernel) (hcov (2, 2, 2))
  rcases i with ⟨a, j⟩
  fin_cases a <;> fin_cases j <;> simp <;>
    linarith [hnn (0, 0), hnn (0, 1), hnn (0, 2), hnn (1, 0), hnn (1, 1), hnn (1, 2), hnn (2, 0), hnn (2, 1), hnn (2, 2)]

/-- The floors `H_i/3 = 1` and coverage of every team. -/
def Feasible (y : Player (Fin 3) → ℚ) : Prop := (∀ i, 3 / 3 ≤ y i) ∧ ∀ t, M.worth t ≤ pay y t

/-- **Proposition `prop:family`.** The protected subsidy is `s(M^ℓ) = 2ℓ = 2`:
the minimum of `y(N) - T` over vectors with `y_i ≥ H_i/3` covering every team. -/
theorem subsidy : (Feasible ystar ∧ ∑ i, ystar i - M.v univ = 2) ∧
    ∀ y, Feasible y → 2 ≤ ∑ i, y i - M.v univ := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel⟩, by rw [T_eq]; decide +kernel⟩, fun y hy => ?_⟩
  obtain ⟨hfl, hcov⟩ := hy
  rw [T_eq, total_expl]
  have s0 : (5 : ℚ) ≤ y (0, 0) + y (1, 1) + y (2, 2) := le_trans (by decide +kernel) (hcov (0, 1, 2))
  linarith [hfl (0, 1), hfl (0, 2), hfl (1, 0), hfl (1, 2), hfl (2, 0), hfl (2, 1)]

/-- **Theorem `thm:integral`, equality case.** For the matching of special teams,
`k = ℓ+1` labels per sector are unmatched and `ω(M^ℓ,P) = w(P) + (1/3)∑_U H_i - T = 2`. -/
theorem omega_eq : ∑ t ∈ Psp, M.worth t + (1/3) * ∑ _i ∈ univ \ Psp.biUnion members, (3 : ℚ)
    - M.v univ = 2 ∧ (univ \ Psp.biUnion members).card = 3 * 2 := by
  rw [T_eq, Psp_worth]; constructor <;> decide +kernel

/-- **Remark `rem:fractional`.** Weight `1/2` on the three diagonal teams and the special
team: `W = 7`, `S = Σ ν_i H_i = 9`, `W + S/3 - T = 1`, and every player is covered at most
once (`μ_i ≤ 1`). -/
def lam : Team (Fin 3) → ℚ := fun t => if t ∈ diag ∨ t = (0, 1, 2) then 1/2 else 0
def mu : Player (Fin 3) → ℚ := fun i => ∑ t, if i ∈ members t then lam t else 0
theorem fractional : (∀ i, mu i ≤ 1) ∧ ∑ t, lam t * M.worth t = 7 ∧
    ∑ i, (1 - mu i) * 3 = 9 ∧ ∑ t, lam t * M.worth t + (∑ i, (1 - mu i) * 3) / 3 - M.v univ = 1 := by
  rw [T_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end TriMarket.SubsidyL1


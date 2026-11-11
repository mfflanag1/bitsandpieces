import TreeCycle.TriMarket

/-!
# The subsidy family `M^ℓ` for `ℓ = 3` (21 players, labels `0..6`)

Proposition `prop:family` of the tree–cycle paper: identity matrices plus, for each
special team `(j₁,j₂,j₃)`, the entries `A(j₁,j₂) = 2`, `B(j₁,j₃) = 1`, `C(j₂,j₃) = 2`.
Special teams: [(0, 3, 6), (1, 4, 0), (2, 5, 1)]. Sectors `0,1,2` here are sectors `1,2,3` in the paper.
-/

namespace TriMarket.SubsidyL3

open Finset TriMarket

/-- The market `M^3`. -/
def M : Market (Fin 7) where
  A := fun t u => (![![1, 0, 0, 2, 0, 0, 0], ![0, 1, 0, 0, 2, 0, 0], ![0, 0, 1, 0, 0, 2, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]] : Fin 7 → Fin 7 → ℚ) t u
  B := fun t v => (![![1, 0, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]] : Fin 7 → Fin 7 → ℚ) t v
  C := fun u v => (![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 2], ![2, 0, 0, 0, 1, 0, 0], ![0, 2, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]] : Fin 7 → Fin 7 → ℚ) u v

/-- The colouring witnesses `x^(r,a₀)` of (`eq:colorwitness`), indexed by the player
`(a₀, r)` they pay `3`. -/
def wit : Player (Fin 7) → Player (Fin 7) → ℚ := fun i k =>
  (![![![![3, 0, 0], ![3, 0, 0], ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0], ![1, 0, 2]], ![![1, 0, 2], ![3, 0, 0], ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0], ![1, 0, 2]], ![![1, 0, 2], ![1, 0, 2], ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0], ![1, 0, 2]], ![![3, 0, 0], ![3, 0, 0], ![3, 0, 0], ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![1, 0, 2]], ![![1, 0, 2], ![3, 0, 0], ![3, 0, 0], ![1, 2, 0], ![3, 0, 0], ![1, 2, 0], ![1, 0, 2]], ![![1, 0, 2], ![1, 0, 2], ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![3, 0, 0], ![1, 0, 2]], ![![3, 0, 0], ![3, 0, 0], ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0], ![3, 0, 0]]], ![![![0, 3, 0], ![2, 1, 0], ![2, 1, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![0, 1, 2], ![0, 3, 0], ![2, 1, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![0, 1, 2], ![0, 1, 2], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![2, 1, 0], ![2, 1, 0], ![2, 1, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![0, 1, 2], ![2, 1, 0], ![2, 1, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![0, 1, 2], ![0, 1, 2], ![2, 1, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 1, 2]], ![![2, 1, 0], ![2, 1, 0], ![2, 1, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0], ![0, 3, 0]]], ![![![0, 0, 3], ![2, 0, 1], ![2, 0, 1], ![0, 2, 1], ![0, 2, 1], ![0, 2, 1], ![0, 0, 3]], ![![0, 0, 3], ![0, 0, 3], ![2, 0, 1], ![0, 2, 1], ![0, 2, 1], ![0, 2, 1], ![0, 0, 3]], ![![0, 0, 3], ![0, 0, 3], ![0, 0, 3], ![0, 2, 1], ![0, 2, 1], ![0, 2, 1], ![0, 0, 3]], ![![2, 0, 1], ![2, 0, 1], ![2, 0, 1], ![0, 0, 3], ![0, 2, 1], ![0, 2, 1], ![0, 0, 3]], ![![0, 0, 3], ![2, 0, 1], ![2, 0, 1], ![0, 2, 1], ![0, 0, 3], ![0, 2, 1], ![0, 0, 3]], ![![0, 0, 3], ![0, 0, 3], ![2, 0, 1], ![0, 2, 1], ![0, 2, 1], ![0, 0, 3], ![0, 0, 3]], ![![2, 0, 1], ![2, 0, 1], ![2, 0, 1], ![0, 2, 1], ![0, 2, 1], ![0, 2, 1], ![0, 0, 3]]]] : Fin 3 → Fin 7 → Fin 7 → Fin 3 → ℚ) i.1 i.2 k.2 k.1

/-- The protected allocation of least total (1 to everybody, 3 to the sector-1 player of
each special team). -/
def ystar : Player (Fin 7) → ℚ := fun i => (![![3, 1, 1], ![3, 1, 1], ![3, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] : Fin 7 → Fin 3 → ℚ) i.2 i.1

def diag : Finset (Team (Fin 7)) := {(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5), (6, 6, 6)}

/-- The matching formed by the special teams. -/
def Psp : Finset (Team (Fin 7)) := {(0, 3, 6), (1, 4, 0), (2, 5, 1)}

lemma diag_matching : IsMatching diag := by unfold IsMatching diag; decide +kernel
lemma Psp_matching : IsMatching Psp := by unfold IsMatching Psp; decide +kernel
lemma diag_worth : ∑ t ∈ diag, M.worth t = 21 := by decide +kernel
lemma Psp_worth : ∑ t ∈ Psp, M.worth t = 15 := by decide +kernel

lemma wit_covers : ∀ i, M.Covers (wit i) := by
  intro i; exact ⟨by revert i; decide +kernel, by revert i; decide +kernel⟩
lemma wit_total : ∀ i, ∑ k, wit i k = 21 := by decide +kernel
lemma wit_pays : ∀ i, wit i i = 3 := by decide +kernel

/-- `T = 3(2ℓ+1) = 21`. -/
theorem T_eq : M.v univ = 21 :=
  (v_univ_eq_of_cover M (wit_covers (0, 0)) diag_matching (wit_total (0, 0)) diag_worth).1

theorem wit_mem (i : Player (Fin 7)) : wit i ∈ M.core := mem_core_of_cover M T_eq (wit_covers i) (wit_total i)

lemma total_expl (p : Player (Fin 7) → ℚ) : ∑ i, p i = p (0, 0) + p (0, 1) + p (0, 2) + p (0, 3) + p (0, 4) + p (0, 5) + p (0, 6) + p (1, 0) + p (1, 1) + p (1, 2) + p (1, 3) + p (1, 4) + p (1, 5) + p (1, 6) + p (2, 0) + p (2, 1) + p (2, 2) + p (2, 3) + p (2, 4) + p (2, 5) + p (2, 6) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]; ring

/-- Every player has core maximum `3`. -/
theorem core_max (i : Player (Fin 7)) : IsCoreMax M i 3 := by
  refine ⟨⟨wit i, wit_mem i, wit_pays i⟩, fun p hp => ?_⟩
  obtain ⟨⟨hnn, hcov⟩, htot⟩ := (mem_core_iff M p).mp hp
  rw [T_eq, total_expl] at htot
  have d0 : (3 : ℚ) ≤ p (0, 0) + p (1, 0) + p (2, 0) := le_trans (by decide +kernel) (hcov (0, 0, 0))
  have d1 : (3 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := le_trans (by decide +kernel) (hcov (1, 1, 1))
  have d2 : (3 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := le_trans (by decide +kernel) (hcov (2, 2, 2))
  have d3 : (3 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := le_trans (by decide +kernel) (hcov (3, 3, 3))
  have d4 : (3 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := le_trans (by decide +kernel) (hcov (4, 4, 4))
  have d5 : (3 : ℚ) ≤ p (0, 5) + p (1, 5) + p (2, 5) := le_trans (by decide +kernel) (hcov (5, 5, 5))
  have d6 : (3 : ℚ) ≤ p (0, 6) + p (1, 6) + p (2, 6) := le_trans (by decide +kernel) (hcov (6, 6, 6))
  rcases i with ⟨a, j⟩
  fin_cases a <;> fin_cases j <;> simp <;>
    linarith [hnn (0, 0), hnn (0, 1), hnn (0, 2), hnn (0, 3), hnn (0, 4), hnn (0, 5), hnn (0, 6), hnn (1, 0), hnn (1, 1), hnn (1, 2), hnn (1, 3), hnn (1, 4), hnn (1, 5), hnn (1, 6), hnn (2, 0), hnn (2, 1), hnn (2, 2), hnn (2, 3), hnn (2, 4), hnn (2, 5), hnn (2, 6)]

/-- The floors `H_i/3 = 1` and coverage of every team. -/
def Feasible (y : Player (Fin 7) → ℚ) : Prop := (∀ i, 3 / 3 ≤ y i) ∧ ∀ t, M.worth t ≤ pay y t

/-- **Proposition `prop:family`.** The protected subsidy is `s(M^ℓ) = 2ℓ = 6`:
the minimum of `y(N) - T` over vectors with `y_i ≥ H_i/3` covering every team. -/
theorem subsidy : (Feasible ystar ∧ ∑ i, ystar i - M.v univ = 6) ∧
    ∀ y, Feasible y → 6 ≤ ∑ i, y i - M.v univ := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel⟩, by rw [T_eq]; decide +kernel⟩, fun y hy => ?_⟩
  obtain ⟨hfl, hcov⟩ := hy
  rw [T_eq, total_expl]
  have s0 : (5 : ℚ) ≤ y (0, 0) + y (1, 3) + y (2, 6) := le_trans (by decide +kernel) (hcov (0, 3, 6))
  have s1 : (5 : ℚ) ≤ y (0, 1) + y (1, 4) + y (2, 0) := le_trans (by decide +kernel) (hcov (1, 4, 0))
  have s2 : (5 : ℚ) ≤ y (0, 2) + y (1, 5) + y (2, 1) := le_trans (by decide +kernel) (hcov (2, 5, 1))
  linarith [hfl (0, 3), hfl (0, 4), hfl (0, 5), hfl (0, 6), hfl (1, 0), hfl (1, 1), hfl (1, 2), hfl (1, 6), hfl (2, 2), hfl (2, 3), hfl (2, 4), hfl (2, 5)]

/-- **Theorem `thm:integral`, equality case.** For the matching of special teams,
`k = ℓ+1` labels per sector are unmatched and `ω(M^ℓ,P) = w(P) + (1/3)∑_U H_i - T = 6`. -/
theorem omega_eq : ∑ t ∈ Psp, M.worth t + (1/3) * ∑ _i ∈ univ \ Psp.biUnion members, (3 : ℚ)
    - M.v univ = 6 ∧ (univ \ Psp.biUnion members).card = 3 * 4 := by
  rw [T_eq, Psp_worth]; constructor <;> decide +kernel

end TriMarket.SubsidyL3


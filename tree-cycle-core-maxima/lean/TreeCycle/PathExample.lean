import TreeCycle.TriMarket

/-!
# Example `ex:partial`: the path `1 — 2 — 3` with one player per sector

Both edge values equal one (`A = A₁₂ = 1`, `C = A₂₃ = 1`, `B = A₁₃ = 0`). Only the
triple produces, `T = 2`, every core maximum equals `2`, and `ρ = 1/3`. This is also
the market showing that the level `1/K` of Theorem `thm:class`(c) is best possible,
for `K = 3`.
-/

namespace TriMarket.PathExample

open Finset TriMarket

/-- The path market with one label. -/
def M : Market (Fin 1) where
  A := fun _ _ => 1
  B := fun _ _ => 0
  C := fun _ _ => 1

/-- The allocation paying `2` to player `i` and `0` to the others. -/
def wit (i : Player (Fin 1)) : Player (Fin 1) → ℚ := fun k => if k = i then 2 else 0

/-- Equal split `(2/3, 2/3, 2/3)`. -/
def eq3 : Player (Fin 1) → ℚ := fun _ => 2 / 3

def H : Player (Fin 1) → ℚ := fun _ => 2

lemma single_matching : IsMatching ({(0, 0, 0)} : Finset (Team (Fin 1))) := by
  unfold IsMatching; decide

theorem T_eq : M.v univ = 2 :=
  (v_univ_eq_of_cover M (p := wit (0, 0)) ⟨by decide +kernel, by decide +kernel⟩ single_matching
    (by decide +kernel) (by decide +kernel)).1

/-- The core is the simplex `{p ≥ 0, p₁ + p₂ + p₃ = 2}`. -/
theorem core_eq (p : Player (Fin 1) → ℚ) :
    p ∈ M.core ↔ (∀ i, 0 ≤ p i) ∧ p (0, 0) + p (1, 0) + p (2, 0) = 2 := by
  have htot : ∑ i, p i = p (0, 0) + p (1, 0) + p (2, 0) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ]; ring
  rw [mem_core_iff, T_eq, htot]
  constructor
  · rintro ⟨⟨hnn, -⟩, h⟩; exact ⟨hnn, h⟩
  · rintro ⟨hnn, h⟩
    refine ⟨⟨hnn, fun t => ?_⟩, h⟩
    obtain ⟨a, b, c⟩ := t
    fin_cases a; fin_cases b; fin_cases c
    simp [Market.worth, pay, M]; linarith

theorem core_max (i : Player (Fin 1)) : IsCoreMax M i 2 := by
  refine ⟨⟨wit i, ?_, by simp [wit]⟩, fun p hp => ?_⟩
  · rw [core_eq]
    revert i; decide +kernel
  · rw [core_eq] at hp
    obtain ⟨hnn, h⟩ := hp
    rcases i with ⟨a, j⟩
    fin_cases a <;> fin_cases j <;> simp <;> linarith [hnn (0, 0), hnn (1, 0), hnn (2, 0)]

/-- `ρ = 1/3`: the equal split is `1/3`-protected and nothing better is possible. -/
theorem rho_eq : (eq3 ∈ M.core ∧ Protected H (1/3) eq3) ∧
    ∀ θ p, p ∈ M.core → Protected H θ p → θ ≤ 1/3 := by
  refine ⟨⟨by rw [core_eq]; decide +kernel, by unfold Protected; decide +kernel⟩, fun θ p hp hprot => ?_⟩
  rw [core_eq] at hp
  have h0 := hprot (0, 0); have h1 := hprot (1, 0); have h2 := hprot (2, 0)
  simp only [H] at h0 h1 h2
  linarith [hp.2]

end TriMarket.PathExample

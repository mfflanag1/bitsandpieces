import ExactGamesLeximin.ExactGames.Staged

/-!
# Appendix A: slack and coalitional monotonicity (the elementary statements)
-/

namespace ExactGames

open Finset

variable {n : ℕ}

/-- Definition A.1: the bump `v^{S,α}`. -/
def bump (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) (α : ℝ) : Finset (Fin n) → ℝ :=
  fun T => if T = S then v S + α else v T

lemma bump_of_ne {v : Finset (Fin n) → ℝ} {S T : Finset (Fin n)} {α : ℝ} (h : T ≠ S) :
    bump v S α T = v T := if_neg h

/-- `Core(v') ⊆ Core(v)` for a bump of a proper coalition with `α > 0`. -/
lemma core_bump_subset {v : Finset (Fin n) → ℝ} {S : Finset (Fin n)} (hS : S ≠ univ)
    {α : ℝ} (hα : 0 < α) : Core (bump v S α) ⊆ Core v := by
  intro x ⟨hN, hx⟩
  refine ⟨by rwa [bump_of_ne hS.symm] at hN, fun T => ?_⟩
  by_cases hT : T = S
  · subst hT; have := hx T; simp [bump] at this; linarith
  · have := hx T; rwa [bump_of_ne hT] at this

/-- **Lemma A.2 (i).** If `α ≤ s_φ(S)` then `Lmin(v') = φ`. -/
theorem lemma_reduce_i {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hφ : IsLmin v φ)
    {S : Finset (Fin n)} (hS : S ≠ univ) {α : ℝ} (hα : 0 < α) (hle : α ≤ slack v φ S) :
    IsLmin (bump v S α) φ := by
  refine ⟨⟨?_, fun T => ?_⟩, fun x hx hne => hφ.2 x (core_bump_subset hS hα hx) hne⟩
  · rw [bump_of_ne hS.symm]; exact hφ.1.1
  · by_cases hT : T = S
    · subst hT; simp only [bump, if_true]; unfold slack at hle; linarith
    · rw [bump_of_ne hT]; exact hφ.1.2 T

/-- **Proposition A.3 (losses are bounded by slack).** For `T ≠ S` and `φ' ∈ Core(v')`:
`φ(T) - φ'(T) ≤ s_φ(T)`, with equality iff `T` is `φ'`-tight in `v'`. -/
theorem prop_loss {v : Finset (Fin n) → ℝ} {φ φ' : Fin n → ℝ} {S T : Finset (Fin n)}
    {α : ℝ} (hφ' : φ' ∈ Core (bump v S α)) (hT : T ≠ S) :
    xs φ T - xs φ' T ≤ slack v φ T ∧
      (xs φ T - xs φ' T = slack v φ T ↔ Tight (bump v S α) φ' T) := by
  have h := hφ'.2 T
  rw [bump_of_ne hT] at h
  unfold slack Tight
  rw [bump_of_ne hT]
  constructor
  · linarith
  · constructor <;> intro e <;> linarith

/-- **Proposition A.4.** If `v'(T)` is attained on `Core(v')` for a coalition `T ⊋ S`, then
`v(T) ≥ v(S) + α + v(T \ S)`. -/
theorem prop_push {v : Finset (Fin n) → ℝ} {S T : Finset (Fin n)} {α : ℝ}
    (hST : S ⊂ T) (hatt : ∃ z ∈ Core (bump v S α), xs z T = bump v S α T) :
    v S + α + v (T \ S) ≤ v T := by
  obtain ⟨z, hz, hzT⟩ := hatt
  have hTS : T ≠ S := fun h => hST.ne h.symm
  rw [bump_of_ne hTS] at hzT
  have h1 := hz.2 S
  have h2 := hz.2 (T \ S)
  simp only [bump, if_true] at h1
  have hTS' : T \ S ≠ S := by
    intro h
    obtain ⟨i, hi⟩ := (sdiff_nonempty.mpr (not_subset_of_ssubset hST))
    have hi' := hi
    rw [h] at hi'
    exact (mem_sdiff.mp hi).2 hi'
  rw [bump_of_ne hTS'] at h2
  have hsplit : xs z T = xs z S + xs z (T \ S) := by
    simp only [xs]; rw [← sum_sdiff hST.subset]; ring
  linarith

end ExactGames

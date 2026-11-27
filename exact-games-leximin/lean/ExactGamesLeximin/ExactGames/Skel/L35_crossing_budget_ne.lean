import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L35: `crossing_budget_ne`

Group: sec7. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Lemma 3.2 (l. 426–445) for a nonempty intersection, without the hypothesis `v(∅) = 0` of `crossing_budget`.

**Proof hint.** Copy the second branch of the proof of `crossing_budget` (`Basic.lean`): `hv _ hne` gives `z`; then the same `linarith`. -/
theorem crossing_budget_ne {n : ℕ} {v : Finset (Fin n) → ℝ} (hv : IsExact v) (hz : ZeroNormalized v)
    {x : Fin n → ℝ} (hx : x ∈ Core v) {S₁ S₂ : Finset (Fin n)} (h₁ : Tight v x S₁)
    (h₂ : Tight v x S₂) (hne : (S₁ ∩ S₂).Nonempty) : slack v x (S₁ ∩ S₂) ≤ xs x (S₁ ∪ S₂)ᶜ := by
  have hsplit : ∀ y : Fin n → ℝ, xs y S₁ + xs y S₂ = xs y (S₁ ∪ S₂) + xs y (S₁ ∩ S₂) :=
    fun y => (sum_union_inter).symm
  have hcompl : ∀ y : Fin n → ℝ, xs y (S₁ ∪ S₂) + xs y (S₁ ∪ S₂)ᶜ = xs y univ :=
    fun y => sum_add_sum_compl _ _
  obtain ⟨z, hz', hzC⟩ := hv _ hne
  have hzR : 0 ≤ xs z (S₁ ∪ S₂)ᶜ := sum_nonneg fun i _ => nonneg_of_core hz hz' i
  have hxR : 0 ≤ xs x (S₁ ∪ S₂)ᶜ := sum_nonneg fun i _ => nonneg_of_core hz hx i
  have e1 := hsplit x; have e2 := hsplit z
  have c1 := hcompl x; have c2 := hcompl z
  have z1 := hz'.2 S₁; have z2 := hz'.2 S₂
  unfold slack; unfold Tight at h₁ h₂
  have hxN := hx.1; have hzN := hz'.1
  linarith

end ExactGames.Skel

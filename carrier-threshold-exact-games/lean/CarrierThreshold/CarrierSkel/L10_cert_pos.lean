import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L10: `cert_pos`

Group: cert. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- In a certificate of value below `γ μ` with `γ > 0` and `s ≥ 0`, `μ > 0`, and `β ≥ μ`.

**Proof hint.** `0 ≤ ∑ T, lam T * s T` (`Finset.sum_nonneg`, `mul_nonneg`) and `∑ < γ * μ` give `0 < γ * μ`,
hence `0 < μ` (`pos_of_mul_pos_right`/`by_contra` + `nlinarith`). For `β`: pick `j ∈ S`; `ind S
j = 1` and the other two terms are `≥ 0`. -/
theorem cert_pos {n : ℕ} {S : Finset (Fin n)} {s : Finset (Fin n) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ} (hc : IsCert S s γ μ lam wt)
    (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ) (hSne : S.Nonempty) :
    0 < μ ∧ ∀ β : ℝ, (∀ j, μ * ind S j + ∑ T, lam T * ind T j + wt j = β) → μ ≤ β := by
  obtain ⟨hlam, hwt, _, _, hcost⟩ := hc
  have hsum0 : 0 ≤ ∑ T, lam T * s T := Finset.sum_nonneg fun T _ => mul_nonneg (hlam T) (hs T)
  have hμ : 0 < μ := by
    have h1 : 0 < γ * μ := by linarith
    exact pos_of_mul_pos_right h1 hγ.le
  refine ⟨hμ, fun β hβ => ?_⟩
  obtain ⟨j, hj⟩ := hSne
  have h1 := hβ j
  have h2 : 0 ≤ ∑ T, lam T * ind T j :=
    Finset.sum_nonneg fun T _ => mul_nonneg (hlam T) (by unfold ind; split_ifs <;> norm_num)
  have h3 : ind S j = 1 := by simp [ind, hj]
  rw [h3] at h1
  linarith [hwt j]

end CarrierSkel

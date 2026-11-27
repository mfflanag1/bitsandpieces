import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases

/-!
# Lemma L39: `heights_of_cert`

Group: quotient. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Normalized row heights (note.md (H) in the Lemma 6 sketch, l. 102–104): `∑_{T ∋ j} λ_T / β = (β
- μ 1[j∈S] - w_j) / β`.

**Proof hint.** `∑ T, lam T * ind T j = ∑ T ∈ (suppOf lam).filter (j ∈ ·), lam T`: both equal `∑ T, if lam T ≠ 0
∧ j ∈ T then lam T else 0` (`Finset.sum_filter`, `suppOf`, `ind`; terms with `lam T = 0`
vanish). Then `Finset.sum_div` and `hβ j` (`eq_sub_of_add_eq`, `div` both sides). -/
theorem heights_of_cert {n : ℕ} {S : Finset (Fin n)} {μ β : ℝ} {lam : Finset (Fin n) → ℝ}
    {wt : Fin n → ℝ} (hβ : ∀ j, μ * ind S j + ∑ T, lam T * ind T j + wt j = β) (j : Fin n) :
    ∑ T ∈ (suppOf lam).filter (fun T => j ∈ T), lam T / β = (β - μ * ind S j - wt j) / β := by
  have hsub : ∑ T ∈ suppOf lam, (if j ∈ T then lam T else 0) =
      ∑ T, (if j ∈ T then lam T else 0) :=
    Finset.sum_subset (Finset.subset_univ _) (fun T _ hT => by
      have h0 : lam T = 0 := by simpa [suppOf] using hT
      simp [h0])
  have hL : ∑ T ∈ (suppOf lam).filter (fun T => j ∈ T), lam T = ∑ T, lam T * ind T j := by
    rw [Finset.sum_filter, hsub]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold ind
    by_cases h : j ∈ T <;> simp [h]
  have hR : ∑ T, lam T * ind T j = β - μ * ind S j - wt j := by
    linarith [hβ j]
  rw [← Finset.sum_div, hL, hR]

end CarrierSkel

import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L04_cap_facts

/-!
# Lemma L05: `cap_cover`

Group: forms. Difficulty guess: medium. Uses: `cap_facts` (L04_cap_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Proof of Theorem 4.1, admissibility: the capped contributions of every fixed form cover every coalition.

**Proof hint.** Paper l. 840–845. Case 1: some `i ∈ S` has `w_k · b_i ≥ T`; then `capC = T` for it, the other terms are `≥ 0` (`cap_facts`), and `Fm(b_S) ≤ Fm(agg b) = T` (`F_mono`, `le_agg`). Use `Finset.single_le_sum`. Case 2: every term is uncapped, so the sum is `Σ_{i∈S} w_k·b_i = w_k·b_S` (`dot_sum`) `≥ Fm(b_S)` (`F_le`). -/
theorem cap_cover {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (k : Fin φ.K) (S : Finset ι) :
    Fm φ (aggS b S) ≤ ∑ i ∈ S, capC φ b k i := by
  have hw : φ.w k ∈ φ.toTech.V := mem_image_of_mem _ (mem_univ _)
  have hT0 : 0 ≤ Tg φ b := by
    unfold Tg
    exact F_nonneg φ.toTech (fun e => by
      simp only [agg, Finset.sum_apply]
      exact sum_nonneg fun i _ => hb i e)
  have hnn : ∀ j, 0 ≤ capC φ b k j := fun j =>
    le_min (sum_nonneg fun e _ => mul_nonneg (φ.nonneg k e) (hb j e)) hT0
  by_cases h : ∃ i ∈ S, Tg φ b ≤ dot (φ.w k) (b i)
  · obtain ⟨i, hi, hT⟩ := h
    have hcap : capC φ b k i = Tg φ b := min_eq_right hT
    have h1 : capC φ b k i ≤ ∑ j ∈ S, capC φ b k j :=
      Finset.single_le_sum (fun j _ => hnn j) hi
    have h2 : Fm φ (aggS b S) ≤ Tg φ b :=
      F_mono φ.toTech (le_agg hb S)
    linarith
  · push_neg at h
    have hcap : ∀ i ∈ S, capC φ b k i = dot (φ.w k) (b i) := fun i hi =>
      min_eq_left (h i hi).le
    rw [Finset.sum_congr rfl hcap, ← dot_sum]
    exact F_le φ.toTech hw

end Withholding.Skel

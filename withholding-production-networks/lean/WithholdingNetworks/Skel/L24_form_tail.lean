import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L23_prod_mix
import WithholdingNetworks.Skel.L22_mix_le_rpow
import WithholdingNetworks.Skel.L04_cap_facts

/-!
# Lemma L24: `form_tail`

Group: forms. Difficulty guess: medium. Uses: `prod_mix` (L23_prod_mix), `mix_le_rpow` (L22_mix_le_rpow), `cap_facts` (L04_cap_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Markov-type bound for one fixed form (paper l. 882–886): `E e^{λ(1 - Σ_{i present} θ_i)} ≤ e^λ β^{ρ}`, `θ_i = a_i/T`, `ρ = Σ_i θ_i`, `β = q + (1-q)e^{-λ}`.

**Proof hint.** `e^{λ(1 - Σ_{i∈P} θ_i)} = e^λ Π_{i∈P} e^{-λθ_i}` (`Real.exp_sum`, `Real.exp_add`, `mul_sum`); pull `e^λ` out; `prod_mix` with `x_i = e^{-λθ_i}`; bound each factor by `mix_le_rpow` (`θ_i ∈ [0,1]` from `cap_facts` and `T > 0`; `Finset.prod_le_prod`); `Π_i β^{θ_i} = β^{Σθ_i}` (`Real.rpow_sum_of_pos`, `β > 0`). -/
theorem form_tail {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (hT : 0 < Tg φ b) (q lam : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hlam : 0 ≤ lam) (k : Fin φ.K) :
    ∑ P ∈ (univ : Finset ι).powerset,
        wt univ P q * Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) ≤
      Real.exp lam * (q + (1 - q) * Real.exp (-lam)) ^ (∑ i, capC φ b k i / Tg φ b) := by
  have hθ : ∀ i, 0 ≤ capC φ b k i / Tg φ b ∧ capC φ b k i / Tg φ b ≤ 1 := by
    intro i
    obtain ⟨h0, h1, _⟩ := cap_facts φ hb k i
    exact ⟨div_nonneg h0 hT.le, (div_le_one hT).2 h1⟩
  have hsplit : ∀ P : Finset ι,
      wt univ P q * Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) =
        Real.exp lam * (wt univ P q * ∏ i ∈ P, Real.exp (-lam * (capC φ b k i / Tg φ b))) := by
    intro P
    have hl : lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b) =
        lam + ∑ i ∈ P, -lam * (capC φ b k i / Tg φ b) := by
      simp only [mul_sub, mul_one, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [hl, Real.exp_add, Real.exp_sum]
    ring
  have hβ : 0 < q + (1 - q) * Real.exp (-lam) := by
    rcases lt_or_eq_of_le hq1 with h | h
    · have := mul_pos (by linarith : (0:ℝ) < 1 - q) (Real.exp_pos (-lam))
      linarith
    · rw [h]; norm_num
  have hsum : ∑ P ∈ (univ : Finset ι).powerset, wt univ P q *
        Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) =
      Real.exp lam * ∏ i, (q + (1 - q) * Real.exp (-lam * (capC φ b k i / Tg φ b))) := by
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), ← Finset.mul_sum, prod_mix]
  rw [hsum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Real.rpow_sum_of_pos hβ]
  exact Finset.prod_le_prod (fun i _ => add_nonneg hq0 (mul_nonneg (by linarith) (Real.exp_pos _).le))
    (fun i _ => mix_le_rpow q lam _ hq0 hq1 hlam (hθ i).1 (hθ i).2)

end Withholding.Skel

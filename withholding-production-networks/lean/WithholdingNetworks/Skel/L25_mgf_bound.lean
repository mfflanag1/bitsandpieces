import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L24_form_tail
import WithholdingNetworks.Skel.L06_cap_present
import WithholdingNetworks.Skel.L04_cap_facts
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L25: `mgf_bound`

Group: forms. Difficulty guess: medium. Uses: `form_tail` (L24_form_tail), `cap_present` (L06_cap_present), `cap_facts` (L04_cap_facts), `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Union bound over the `K` forms (paper l. 886–890), in exponential-moment form: `E e^{α ρ_W} ≤ K e^λ` with `α = -log β`.

**Proof hint.** For each `P`, the selected form `W = Wsel P` has `Σ_{i∈P} θ_i(W) = Fm(b_P)/T ≤ 1` (`cap_present`, `F_mono`), so `1 ≤ e^{λ(1 - Σ_{i∈P}θ_i(W))}`; hence `e^{αρ_W} ≤ Σ_k e^{αρ_k} e^{λ(1-Σ_{i∈P}θ_i(k))}` (`single_le_sum`, all terms `≥ 0`). Multiply by `wt P ≥ 0`, sum over `P`, swap (`sum_comm`), apply `form_tail` for each `k`, and `e^{αρ_k} β^{ρ_k} = 1` (`Real.rpow_def_of_pos`, `Real.exp_log`). `Σ_k 1 = K` (`Fin` card). Note `0 < β ≤ 1`. -/
theorem mgf_bound {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (hT : 0 < Tg φ b) (q lam : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hlam : 0 ≤ lam) :
    ∑ P ∈ (univ : Finset ι).powerset, wt univ P q *
        Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) *
          ∑ i, capC φ b (Wsel φ b P) i / Tg φ b) ≤
      (φ.K : ℝ) * Real.exp lam := by
  have hβpos : 0 < q + (1 - q) * Real.exp (-lam) := by
    rcases lt_or_eq_of_le hq1 with h | h
    · have := mul_pos (by linarith : (0:ℝ) < 1 - q) (Real.exp_pos (-lam))
      linarith
    · rw [h]; norm_num
  have hrho : ∀ s : ℝ, Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * s) *
      (q + (1 - q) * Real.exp (-lam)) ^ s = 1 := by
    intro s
    rw [Real.rpow_def_of_pos hβpos, ← Real.exp_add,
      show -Real.log (q + (1 - q) * Real.exp (-lam)) * s + Real.log (q + (1 - q) * Real.exp (-lam)) * s
        = 0 by ring, Real.exp_zero]
  have hcap : ∀ P : Finset ι, ∑ i ∈ P, capC φ b (Wsel φ b P) i / Tg φ b ≤ 1 := by
    intro P
    rw [← Finset.sum_div, cap_present φ hb P]
    exact (div_le_one hT).2 (F_mono φ.toTech (le_agg hb P))
  have hpt : ∀ P : Finset ι,
      Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b) ≤
        ∑ k : Fin φ.K, Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) *
            ∑ i, capC φ b k i / Tg φ b) *
          Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) := by
    intro P
    have hnn : ∀ k : Fin φ.K, 0 ≤ Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) *
        ∑ i, capC φ b k i / Tg φ b) * Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) :=
      fun k => by positivity
    calc Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b)
        = Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b)
            * 1 := (mul_one _).symm
      _ ≤ Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b)
            * Real.exp (lam * (1 - ∑ i ∈ P, capC φ b (Wsel φ b P) i / Tg φ b)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Real.one_le_exp
          exact mul_nonneg hlam (by linarith [hcap P])
      _ ≤ _ := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ (Wsel φ b P))
  have hwt : ∀ P : Finset ι, 0 ≤ wt univ P q :=
    fun P => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  calc ∑ P ∈ (univ : Finset ι).powerset, wt univ P q *
        Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b (Wsel φ b P) i / Tg φ b)
      ≤ ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ k : Fin φ.K,
          Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) * ∑ i, capC φ b k i / Tg φ b) *
            Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hpt P) (hwt P)
    _ = ∑ k : Fin φ.K, Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) *
            ∑ i, capC φ b k i / Tg φ b) *
          ∑ P ∈ (univ : Finset ι).powerset, wt univ P q *
            Real.exp (lam * (1 - ∑ i ∈ P, capC φ b k i / Tg φ b)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun P _ => by ring
    _ ≤ ∑ k : Fin φ.K, Real.exp (-Real.log (q + (1 - q) * Real.exp (-lam)) *
            ∑ i, capC φ b k i / Tg φ b) *
          (Real.exp lam * (q + (1 - q) * Real.exp (-lam)) ^ (∑ i, capC φ b k i / Tg φ b)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (form_tail φ hb hT q lam hq0 hq1 hlam k) (Real.exp_nonneg _)
    _ = ∑ _k : Fin φ.K, Real.exp lam := Finset.sum_congr rfl fun k _ => by
        linear_combination (Real.exp lam) * hrho (∑ i, capC φ b k i / Tg φ b)
    _ = (φ.K : ℝ) * Real.exp lam := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Withholding.Skel

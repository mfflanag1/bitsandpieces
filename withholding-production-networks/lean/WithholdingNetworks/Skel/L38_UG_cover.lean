import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd
import WithholdingNetworks.Skel.L33_fd_superadd
import WithholdingNetworks.Skel.L32_fd_zero

/-!
# Lemma L38: `UG_cover`

Group: fd. Difficulty guess: medium. Uses: `fd_superadd` (L33_fd_superadd), `fd_zero` (L32_fd_zero).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Prop. 4.5: `U` covers every coalition, for every `F ∈ 𝔉_d` (no supporting prices needed).

**Proof hint.** Proof change (the paper uses a supporting price at `C`): let `s = |S| ≥ 1` (for `S = ∅` use `fd_zero`). Jensen (`hG.concave.le_map_sum` with weights `1/s` at the points `C - b_i ∈ Set.Ici 0`): `(1/s)Σ_{i∈S} G(C - b_i) ≤ G(C - b_S/s)`. Hence `Σ_{i∈S} U_i = sG(C) - Σ G(C-b_i) ≥ s[G(C) - G(C - b_S/s)] ≥ s G(b_S/s) = G(b_S)` by `fd_superadd` (`C - b_S/s ≥ 0` since `b_S ≤ C`) and `hG.homog`. -/
theorem UG_cover {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) {b : ι → Fin d → ℝ} (hb : Nonneg b) (S : Finset ι) :
    G (aggS b S) ≤ ∑ i ∈ S, UG G b i := by
  by_cases hS : S = ∅
  · subst hS
    simp only [aggS, Finset.sum_empty]
    exact (fd_zero hG).le
  have hn0 : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  have hn1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn0
  have hnpos : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hne : (S.card : ℝ) ≠ 0 := hnpos.ne'
  have hA0e : ∀ e, 0 ≤ aggS b S e := fun e => by
    simp only [aggS, Finset.sum_apply]; exact sum_nonneg fun h _ => hb h e
  have hAC : ∀ e, aggS b S e ≤ agg b e := fun e => le_agg hb S e
  have hinv : 1 / (S.card : ℝ) ≤ 1 := by rw [div_le_one hnpos]; exact hn1
  have hw0 : (0 : Fin d → ℝ) ≤ (1 / (S.card : ℝ)) • aggS b S := fun e => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg zero_le_one hnpos.le) (hA0e e)
  have hwC : ∀ e, ((1 / (S.card : ℝ)) • aggS b S) e ≤ agg b e := fun e => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hAC e, hA0e e, mul_nonneg (sub_nonneg.2 hinv) (hA0e e)]
  have hz0 : (0 : Fin d → ℝ) ≤ agg b - (1 / (S.card : ℝ)) • aggS b S := fun e => by
    simp only [Pi.sub_apply, Pi.zero_apply]; linarith [hwC e]
  have hsumw : ∑ i ∈ S, (1 / (S.card : ℝ)) • (agg b - b i)
      = agg b - (1 / (S.card : ℝ)) • aggS b S := by
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, aggS]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      ← mul_assoc, one_div_mul_cancel hne, one_mul]
  have hJ := hG.concave.le_map_sum (t := S) (w := fun _ => 1 / (S.card : ℝ))
    (p := fun i => agg b - b i) (fun _ _ => div_nonneg zero_le_one hnpos.le)
    (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hne)
    (fun i _ => Set.mem_Ici.mpr (agg_sub_nonneg hb i))
  simp only [smul_eq_mul] at hJ
  rw [hsumw] at hJ
  have hsumG : ∑ i ∈ S, G (agg b - b i)
      ≤ (S.card : ℝ) * G (agg b - (1 / (S.card : ℝ)) • aggS b S) := by
    have e1 : ∑ i ∈ S, G (agg b - b i)
        = (S.card : ℝ) * ∑ i ∈ S, 1 / (S.card : ℝ) * G (agg b - b i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
    rw [e1]
    exact mul_le_mul_of_nonneg_left hJ hnpos.le
  have hsplit : ∑ i ∈ S, UG G b i
      = (S.card : ℝ) * G (agg b) - ∑ i ∈ S, G (agg b - b i) := by
    unfold UG
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hs := fd_superadd hG (agg b - (1 / (S.card : ℝ)) • aggS b S)
    ((1 / (S.card : ℝ)) • aggS b S) hz0 hw0
  rw [sub_add_cancel] at hs
  have hhom := hG.homog (S.card : ℝ) hnpos ((1 / (S.card : ℝ)) • aggS b S) hw0
  rw [smul_smul, mul_one_div_cancel hne, one_smul] at hhom
  have hcomb : (S.card : ℝ) * G (agg b - (1 / (S.card : ℝ)) • aggS b S)
      + (S.card : ℝ) * G ((1 / (S.card : ℝ)) • aggS b S) ≤ (S.card : ℝ) * G (agg b) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hs hnpos.le
  rw [hsplit]
  linarith

end Withholding.Skel

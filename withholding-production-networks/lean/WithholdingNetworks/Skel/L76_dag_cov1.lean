import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L75_dag_fan_avg
import WithholdingNetworks.Skel.L54_exists_sub_avg

/-!
# Lemma L76: `dag_cov1`

Group: dag. Difficulty guess: medium. Uses: `dag_fan_avg` (L75_dag_fan_avg), `exists_sub_avg` (L54_exists_sub_avg).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- First coalition of Appendix E: one low middle edge in each module, with random fans: `Σ_h ν_h x_h + Q/R ≥ 1` (paper l. 2088–2090).

**Proof hint.** Choose in each module a low middle edge with payment `≤ lowS/(m - |H i|)` (`exists_sub_avg`, `q = 1`) and apply `dag_fan_avg` with `V = 1` and these singletons (`dagProf` of a low middle edge is `1`). -/
theorem dag_cov1 {k m R : ℕ} (hk : 0 < k) (d0 : ℕ) (hm : d0 < m) (hR : 1 ≤ R)
    (y : (DE k m R → ℝ) → DE k m R → ℝ) (hy : AdmissibleS dagWorth y) (H : Cfg k m)
    (hH : ∀ i, (H i).card ≤ d0) :
    1 ≤ ∑ i, lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card) + auxPay y H / R := by
  have hd : ∀ i, (H i).card < m := fun i => lt_of_le_of_lt (hH i) hm
  have hcardR : ∀ i, ((univ \ H i).card : ℝ) = (m : ℝ) - ((H i).card : ℝ) := by
    intro i
    rw [Finset.card_univ_diff, Fintype.card_fin, Nat.cast_sub (le_of_lt (hd i))]
  have hq : ∀ i, 1 ≤ (univ \ H i).card := by
    intro i
    rw [Finset.card_univ_diff, Fintype.card_fin]
    have := hd i
    omega
  have hs : ∀ i, 0 < (univ \ H i).card := fun i => lt_of_lt_of_le one_pos (hq i)
  choose t ht_sub ht_card ht_sum using fun i => exists_sub_avg (univ \ H i) (midPay y H i) 1 (hq i) (hs i)
  have hV : ∀ i, (1 : ℝ) ≤ ∑ j ∈ t i, dagProf (R := R) H (i, .uv j) := by
    intro i
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (ht_card i)
    have haH : a ∉ H i := by
      have hmem : a ∈ univ \ H i := ht_sub i (by rw [ha]; exact Finset.mem_singleton_self a)
      exact (Finset.mem_sdiff.1 hmem).2
    rw [ha, Finset.sum_singleton]
    simp only [dagProf]
    rw [if_neg haH]
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcomb := dag_fan_avg hk hm1 hR y hy H t 1 zero_le_one (by nlinarith) hV
  have hb : ∀ i, ∑ j ∈ t i, midPay y H i j ≤ lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card) := by
    intro i
    have h := ht_sum i
    rw [Nat.cast_one, hcardR i] at h
    rw [← hcardR i]
    unfold lowS
    calc ∑ j ∈ t i, midPay y H i j ≤ 1 / ((m : ℝ) - ((H i).card : ℝ)) * ∑ o ∈ univ \ H i, midPay y H i o := h
      _ = (∑ o ∈ univ \ H i, midPay y H i o) / ((m : ℝ) - ((H i).card : ℝ)) := one_div_mul_eq_div _ _
      _ = (∑ o ∈ univ \ H i, midPay y H i o) / ((univ \ H i).card : ℝ) := by rw [hcardR i]
  have hsum : ∑ i, ∑ j ∈ t i, midPay y H i j ≤ ∑ i, lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card) :=
    Finset.sum_le_sum (fun i _ => hb i)
  linarith

end Withholding.Skel

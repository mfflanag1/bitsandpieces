import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L75_dag_fan_avg
import WithholdingNetworks.Skel.L54_exists_sub_avg

/-!
# Lemma L77: `dag_cov2`

Group: dag. Difficulty guess: medium. Uses: `dag_fan_avg` (L75_dag_fan_avg), `exists_sub_avg` (L54_exists_sub_avg).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Second coalition of Appendix E: `q0 = m-d0+1` low middle edges in each module of type `< d0` and one high middle edge in each module of type `d0` (paper l. 2090–2093).

**Proof hint.** As `leo_cov2`, choosing the branches by `exists_sub_avg`, then `dag_fan_avg` with `V = q0` (`q0 ≤ m ≤ m²`; a high edge alone carries `m ≥ q0`). -/
theorem dag_cov2 {k m R : ℕ} (hk : 0 < k) (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m) (hR : 1 ≤ R)
    (y : (DE k m R → ℝ) → DE k m R → ℝ) (hy : AdmissibleS dagWorth y) (H : Cfg k m)
    (hH : ∀ i, (H i).card ≤ d0) :
    ((m : ℝ) - d0 + 1) ≤ ((m : ℝ) - d0 + 1) * ∑ i ∈ univ.filter (fun i => (H i).card < d0),
        lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card) +
      ∑ i ∈ univ.filter (fun i => (H i).card = d0), highS (midPay y H i) (H i) / d0 + auxPay y H / R := by
  have hcardR' : ∀ i, ((univ \ H i).card : ℝ) = (m : ℝ) - ((H i).card : ℝ) := by
    intro i
    rw [Finset.card_univ_diff, Fintype.card_fin, Nat.cast_sub (le_of_lt (lt_of_le_of_lt (hH i) hm))]
  have hd1 : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  have hdm : (d0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨V0, hV0def⟩ : ∃ V0 : ℝ, V0 = (m : ℝ) - d0 + 1 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V0 := by rw [hV0def]; linarith
  have hVm : V0 ≤ (m : ℝ) ^ 2 := by rw [hV0def]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin k → ℝ, g = fun i => if (H i).card < d0
      then V0 * (lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card))
      else highS (midPay y H i) (H i) / d0 := ⟨_, rfl⟩
  have hpt : ∀ i, ∃ t : Finset (Fin m), t ⊆ univ ∧ V0 ≤ ∑ j ∈ t, dagProf (R := R) H (i, .uv j) ∧
      ∑ j ∈ t, midPay y H i j ≤ g i := by
    intro i
    rw [hg]
    by_cases hc : (H i).card < d0
    · simp only [if_pos hc]
      have hq : m - d0 + 1 ≤ (univ \ H i).card := by
        rw [Finset.card_univ_diff, Fintype.card_fin]
        omega
      have hs : 0 < (univ \ H i).card := by omega
      obtain ⟨t, hts, htc, htsum⟩ := exists_sub_avg (univ \ H i) (midPay y H i) (m - d0 + 1) hq hs
      have hcast : ((m - d0 + 1 : ℕ) : ℝ) = (m : ℝ) - d0 + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : d0 ≤ m), Nat.cast_one]
      refine ⟨t, subset_univ _, ?_, ?_⟩
      · have h1 : ∑ j ∈ t, dagProf (R := R) H (i, .uv j) = ∑ j ∈ t, (1 : ℝ) :=
          Finset.sum_congr rfl (fun j hj => by
            have hjH : j ∉ H i := (Finset.mem_sdiff.1 (hts hj)).2
            simp only [dagProf]
            rw [if_neg hjH])
        rw [h1, Finset.sum_const, htc, nsmul_eq_mul, mul_one, hcast, hV0def]
      · unfold lowS
        calc ∑ j ∈ t, midPay y H i j ≤ ((m - d0 + 1 : ℕ) : ℝ) / ((univ \ H i).card : ℝ) *
                ∑ o ∈ univ \ H i, midPay y H i o := htsum
          _ = V0 * ((∑ o ∈ univ \ H i, midPay y H i o) / ((m : ℝ) - (H i).card)) := by
            rw [hcast, hV0def, hcardR' i]
            ring
    · have hceq : (H i).card = d0 := by have := hH i; omega
      simp only [if_neg hc]
      obtain ⟨t, hts, htc, htsum⟩ := exists_sub_avg (H i) (midPay y H i) 1 (by omega) (by omega)
      refine ⟨t, subset_univ _, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 htc
        have haH : a ∈ H i := hts (by rw [ha]; exact Finset.mem_singleton_self a)
        rw [ha, Finset.sum_singleton]
        simp only [dagProf]
        rw [if_pos haH, hV0def]
        linarith
      · rw [Nat.cast_one, hceq] at htsum
        unfold highS
        calc ∑ j ∈ t, midPay y H i j ≤ 1 / (d0 : ℝ) * ∑ o ∈ H i, midPay y H i o := htsum
          _ = (∑ o ∈ H i, midPay y H i o) / (d0 : ℝ) := by ring
  choose t ht_sub ht_V ht_pay using hpt
  have hdag := dag_fan_avg hk hm1 hR y hy H t V0 hV0 hVm ht_V
  have hsum : ∑ i, ∑ j ∈ t i, midPay y H i j ≤ ∑ i, g i :=
    Finset.sum_le_sum (fun i _ => ht_pay i)
  have hgsum : ∑ i, g i = V0 * ∑ i ∈ univ.filter (fun i => (H i).card < d0),
        lowS (midPay y H i) (H i) / ((m : ℝ) - (H i).card) +
      ∑ i ∈ univ.filter (fun i => (H i).card = d0), highS (midPay y H i) (H i) / d0 := by
    have hfilt : univ.filter (fun i => ¬ (H i).card < d0) =
        univ.filter (fun i => (H i).card = d0) :=
      Finset.filter_congr (fun i _ => by have := hH i; omega)
    rw [hg]
    simp only
    rw [Finset.sum_ite, Finset.mul_sum, hfilt]
  rw [hgsum] at hsum
  rw [← hV0def]
  linarith

end Withholding.Skel

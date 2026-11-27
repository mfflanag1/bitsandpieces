import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L54_exists_sub_avg

/-!
# Lemma L55: `leo_cov1`

Group: leo. Difficulty guess: medium. Uses: `exists_sub_avg` (L54_exists_sub_avg).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- First coalition of the proof of Lemma 4.7 (paper l. 1918–1919): one low owner of every resource, worth `1`; averaged over the low owners.

**Proof hint.** For each `j` pick a low owner `o_j ∉ H j` whose payment is at most the average `lowS/(m-|H j|)` (`exists_sub_avg` with `q = 1`, or `Finset.exists_min_image`; the low set has `m - |H j| ≥ 1` elements). The coalition `S = univ.image (fun j => (j, o_j))` has worth `1`: each resource's sum is the single report `1` (`Finset.filter` of the image is `{(j,o_j)}`, `cfgProf`). Coverage (`hy.cover`) gives `1 ≤ Σ_j y(j,o_j) ≤ Σ_j lowS_j/(m-|H j|)` (`sum_image`). -/
theorem leo_cov1 {k m : ℕ} [NeZero k] (d0 : ℕ) (hm : d0 < m)
    (y : (Fin k × Fin m → ℝ) → Fin k × Fin m → ℝ) (hy : AdmissibleS leoS y) (H : Cfg k m)
    (hH : ∀ j, (H j).card ≤ d0) :
    1 ≤ ∑ j, lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card) := by
  have hpick : ∀ j : Fin k, ∃ o : Fin m, o ∉ H j ∧
      y (cfgProf H) (j, o) ≤ lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card) := by
    intro j
    have hle : (H j).card ≤ m := by have := hH j; omega
    have hs : 0 < (univ \ H j).card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]; have := hH j; omega
    obtain ⟨t, ht, hcard, hsum⟩ := exists_sub_avg (univ \ H j) (fun o => y (cfgProf H) (j, o)) 1
      (by omega) hs
    obtain ⟨o, rfl⟩ := card_eq_one.1 hcard
    refine ⟨o, (mem_sdiff.1 (ht (mem_singleton_self o))).2, ?_⟩
    have hc : (((univ \ H j).card : ℕ) : ℝ) = (m:ℝ) - ((H j).card : ℝ) := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin, Nat.cast_sub hle]
    rw [sum_singleton, hc, Nat.cast_one, one_div] at hsum
    unfold lowS
    rw [div_eq_inv_mul]
    exact hsum
  choose oj hoj hyle using hpick
  set S : Finset (Fin k × Fin m) := univ.image (fun j => (j, oj j)) with hSdef
  have hS : ∀ j, S.filter (fun o => o.1 = j) = {(j, oj j)} := by
    intro j
    ext ⟨a, b⟩
    simp [hSdef]
    aesop
  have hlow : 1 ≤ leoS (cfgProf H) S := by
    unfold leoS
    apply Finset.le_inf'
    intro j _
    rw [hS j, sum_singleton]
    simp [cfgProf, hoj j]
  have hnn : ∀ o, 0 ≤ cfgProf H o := by
    intro o; unfold cfgProf; split_ifs <;> positivity
  have hcov := hy.cover (cfgProf H) (fun o => hnn o) S
  have hsumS : ∑ o ∈ S, y (cfgProf H) o = ∑ j, y (cfgProf H) (j, oj j) :=
    Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)
  calc (1 : ℝ) ≤ leoS (cfgProf H) S := hlow
    _ ≤ ∑ o ∈ S, y (cfgProf H) o := hcov
    _ = ∑ j, y (cfgProf H) (j, oj j) := hsumS
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hyle j)

end Withholding.Skel

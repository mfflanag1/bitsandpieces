import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier
import WithholdingNetworks.Skel.L54_exists_sub_avg

/-!
# Lemma L56: `leo_cov2`

Group: leo. Difficulty guess: medium. Uses: `exists_sub_avg` (L54_exists_sub_avg).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Second coalition of the proof of Lemma 4.7 (paper l. 1920–1923): `m-d0+1` low owners of every resource of type `< d0` and one high owner of every resource of type `d0`; worth `≥ m-d0+1`.

**Proof hint.** Choose, by `exists_sub_avg`, a set of `q0 = m-d0+1` low owners of each type-`<d0` resource with total `≤ q0·lowS/(m-h)` (there are `m-h ≥ q0` low owners), and a high owner of each type-`d0` resource with payment `≤ highS/d0` (`q = 1`). The coalition's resource sums are `q0` (low owners report `1`) or `m ≥ q0` (one high owner), so its worth is `≥ q0` (`le_inf'`). Coverage gives the claim. -/
theorem leo_cov2 {k m : ℕ} [NeZero k] (d0 : ℕ) (hd0 : 1 ≤ d0) (hm : d0 < m)
    (y : (Fin k × Fin m → ℝ) → Fin k × Fin m → ℝ) (hy : AdmissibleS leoS y) (H : Cfg k m)
    (hH : ∀ j, (H j).card ≤ d0) :
    ((m : ℝ) - d0 + 1) ≤ ((m : ℝ) - d0 + 1) * ∑ j ∈ univ.filter (fun j => (H j).card < d0),
        lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card) +
      ∑ j ∈ univ.filter (fun j => (H j).card = d0), highS (fun o => y (cfgProf H) (j, o)) (H j) / d0 := by
  have hq0 : ((m - d0 + 1 : ℕ) : ℝ) = (m : ℝ) - d0 + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm.le]
  have hcardc : ∀ j, (((univ \ H j).card : ℕ) : ℝ) = (m : ℝ) - ((H j).card : ℝ) := by
    intro j
    rw [Finset.card_univ_sdiff, Fintype.card_fin, Nat.cast_sub ((hH j).trans hm.le)]
  have hd1 : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  have hpick : ∀ j : Fin k, ∃ T : Finset (Fin m),
      ((H j).card < d0 → T ⊆ univ \ H j ∧ T.card = m - d0 + 1 ∧
          ∑ o ∈ T, y (cfgProf H) (j, o) ≤
            ((m : ℝ) - d0 + 1) * (lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card))) ∧
      ((H j).card = d0 → T.card = 1 ∧ T ⊆ H j ∧
          ∑ o ∈ T, y (cfgProf H) (j, o) ≤ highS (fun o => y (cfgProf H) (j, o)) (H j) / d0) := by
    intro j
    by_cases h : (H j).card < d0
    · obtain ⟨T, hT, hcard, hsum⟩ := exists_sub_avg (univ \ H j) (fun o => y (cfgProf H) (j, o))
        (m - d0 + 1) (by rw [Finset.card_univ_sdiff, Fintype.card_fin]; have := hH j; omega)
        (by rw [Finset.card_univ_sdiff, Fintype.card_fin]; have := hH j; omega)
      refine ⟨T, fun _ => ⟨hT, hcard, ?_⟩, fun h' => absurd h' (by omega)⟩
      rw [hcardc j, hq0] at hsum
      unfold lowS
      calc _ ≤ _ := hsum
        _ = _ := by ring
    · have heq : (H j).card = d0 := by have := hH j; omega
      obtain ⟨T, hT, hcard, hsum⟩ := exists_sub_avg (H j) (fun o => y (cfgProf H) (j, o)) 1
        (by omega) (by omega)
      refine ⟨T, fun h' => absurd h' h, fun _ => ⟨hcard, hT, ?_⟩⟩
      rw [heq] at hsum
      unfold highS
      calc _ ≤ _ := hsum
        _ = _ := by rw [Nat.cast_one]; ring
  choose T hT using hpick
  have hnn : ∀ o, 0 ≤ cfgProf H o := by
    intro o; unfold cfgProf; split_ifs <;> positivity
  set S : Finset (Fin k × Fin m) := univ.filter (fun p => p.2 ∈ T p.1) with hSdef
  have hfib : ∀ j, S.filter (fun p => p.1 = j) = (T j).image (fun o => (j, o)) := by
    intro j
    ext ⟨a, b⟩
    simp only [hSdef, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hb, rfl⟩
      exact ⟨b, hb, rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨hc, rfl⟩
  have hsumS : ∀ g : Fin k × Fin m → ℝ, ∑ p ∈ S, g p = ∑ j, ∑ b ∈ T j, g (j, b) := by
    intro g
    rw [← Finset.sum_fiberwise S Prod.fst g]
    apply Finset.sum_congr rfl
    intro j _
    rw [hfib j, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
  have hlow : ((m : ℝ) - d0 + 1) ≤ leoS (cfgProf H) S := by
    unfold leoS
    apply Finset.le_inf'
    intro j _
    rw [hfib j, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    by_cases h : (H j).card < d0
    · obtain ⟨hT1, hcard, _⟩ := (hT j).1 h
      have hone : ∑ b ∈ T j, cfgProf H (j, b) = ∑ b ∈ T j, (1 : ℝ) :=
        Finset.sum_congr rfl (fun b hb => by
          have hnot := (mem_sdiff.1 (hT1 hb)).2
          simp [cfgProf, hnot])
      rw [hone, sum_const, nsmul_eq_mul, mul_one, hcard, hq0]
    · have heq : (H j).card = d0 := by have := hH j; omega
      obtain ⟨hcardT, hTsub, _⟩ := (hT j).2 heq
      obtain ⟨o, ho'⟩ := card_eq_one.1 hcardT
      have ho : o ∈ H j := hTsub (by rw [ho']; exact mem_singleton_self o)
      have hval : cfgProf H (j, o) = (m : ℝ) := by simp [cfgProf, ho]
      rw [ho', sum_singleton, hval]
      have hmr : ((d0 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.le
      linarith
  have hcov := hy.cover (cfgProf H) hnn S
  have hsy : ∑ p ∈ S, y (cfgProf H) p = ∑ j, ∑ b ∈ T j, y (cfgProf H) (j, b) :=
    hsumS (fun p => y (cfgProf H) p)
  have hterm : ∀ j, ∑ b ∈ T j, y (cfgProf H) (j, b) ≤
      (if (H j).card < d0 then ((m : ℝ) - d0 + 1) *
          (lowS (fun o => y (cfgProf H) (j, o)) (H j) / ((m : ℝ) - (H j).card)) else 0) +
      (if (H j).card = d0 then highS (fun o => y (cfgProf H) (j, o)) (H j) / d0 else 0) := by
    intro j
    by_cases h : (H j).card < d0
    · have := ((hT j).1 h).2.2
      rw [if_pos h, if_neg (by omega)]
      linarith
    · have := ((hT j).2 (by have := hH j; omega)).2.2
      rw [if_neg h, if_pos (by have := hH j; omega)]
      linarith
  refine le_trans hlow (le_trans hcov (le_trans (le_of_eq hsy) ?_))
  refine le_trans (Finset.sum_le_sum (fun j _ => hterm j)) (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]

end Withholding.Skel

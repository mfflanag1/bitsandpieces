import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced
import CarrierThreshold.CarrierSkel.Data42
import CarrierThreshold.CarrierSkel.L29_card_le_three
import CarrierThreshold.CarrierSkel.L30_sel_eq_triple
import CarrierThreshold.CarrierSkel.L31_sound_dep
import CarrierThreshold.CarrierSkel.L32_sound_incons
import CarrierThreshold.CarrierSkel.L33_sound_sol
import CarrierThreshold.CarrierSkel.L34_ssum_cast

/-!
# Lemma L36: `reduced42`

Group: reduced. Difficulty guess: hard. Uses: `card_le_three` (L29_card_le_three), `sel_eq_triple` (L30_sel_eq_triple), `sound_dep` (L31_sound_dep), `sound_incons` (L32_sound_incons), `sound_sol` (L33_sound_sol), `ssum_cast` (L34_ssum_cast).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Reduced `4+2` classification (note.md Lemma 6, `(4,2)` bullet, l. 106): in the quotient
`(x_{z₁}-x_{z₂}, x_{p₁}, x_{p₂})`, an admissible zero-floor height `h < 1` with two distinct
subset sums below it forces a column `(±1, 1, 1)` (the coalition `P ∪ {z}` of the exceptional
collection) of weight `≥ 1 - h`.

**Proof hint.** As `reduced33`, with `table42_cover`, `table42_good`, `Good42` and `Mode2 vec42 (lget z) i j k`.
`sel = ∅` is impossible (`heq 1` reads `0 = 1`). The admissibility hypotheses of `Mode2` follow
from `hadm₁`, `hadm₂` and the membership part of `ssum_cast` for `J₀`; its `∃ a, inSel …`
conclusion gives `a ∈ sel` (`hsel`) and `lget z a = ζ a` (`sound_sol`). -/
theorem reduced42 (sel : Finset (Fin 12)) (ζ : Fin 12 → ℝ) (hpos : ∀ a ∈ sel, 0 < ζ a)
    (heq : ∀ r, ∑ a ∈ sel, ζ a * (vec42 a r : ℝ) = c42 r)
    (hind : ∀ y : Fin 12 → ℝ, (∀ r, ∑ a ∈ sel, y a * (vec42 a r : ℝ) = 0) → ∀ a ∈ sel, y a = 0)
    (J₀ J₁ J₂ : Finset (Fin 12)) (h₀ : J₀ ⊆ sel) (h₁ : J₁ ⊆ sel) (h₂ : J₂ ⊆ sel)
    (hadm₁ : ∀ a ∈ sel, vec42 a 0 = 1 → a ∈ J₀) (hadm₂ : ∀ a ∈ J₀, vec42 a 0 ≠ -1)
    (hlt₀ : ∑ a ∈ J₀, ζ a < 1) (hlt₁ : ∑ a ∈ J₁, ζ a < ∑ a ∈ J₀, ζ a)
    (hlt₂ : ∑ a ∈ J₂, ζ a < ∑ a ∈ J₀, ζ a) (hne : ∑ a ∈ J₁, ζ a ≠ ∑ a ∈ J₂, ζ a) :
    ∃ a ∈ sel, vec42 a 0 ≠ 0 ∧ vec42 a 1 = 1 ∧ vec42 a 2 = 1 ∧ 1 - (∑ b ∈ J₀, ζ b) ≤ ζ a := by
  classical
  by_cases hsel : sel = ∅
  · exfalso
    have h1 := heq 1
    rw [hsel] at h1
    simp [c42] at h1
  have hselne : sel.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsel
  obtain ⟨i, j, k, hij, hjk, hmem⟩ := sel_eq_triple sel hselne (card_le_three vec42 sel hind)
  have hgood : ∃ c : Cert, Good42 (i, j, k, c) := by
    obtain ⟨e, he, hkey⟩ := List.mem_map.mp (table42_cover i j k hij hjk)
    obtain ⟨i', j', k', c⟩ := e
    simp only [Prod.mk.injEq] at hkey
    obtain ⟨h1, h2, h3⟩ := hkey
    subst h1 h2 h3
    exact ⟨c, table42_good _ he⟩
  obtain ⟨c, hc⟩ := hgood
  cases c with
  | dep y => exact (sound_dep vec42 i j k y hc sel hmem hind).elim
  | incons p => exact (sound_incons vec42 c42 i j k p hc sel hmem ζ heq).elim
  | sol z =>
    obtain ⟨hz, hmode⟩ := hc
    have hζ : ∀ a, inSel i j k a → ζ a = (lget z a : ℝ) := fun a ha =>
      sound_sol vec42 c42 i j k z hz sel hmem ζ heq hind a ((hmem a).2 ha)
    have hpos' : ∀ a, inSel i j k a → 0 < lget z a := fun a ha => by
      have h := hpos a ((hmem a).2 ha)
      rw [hζ a ha] at h
      exact_mod_cast h
    have hp0 := ssum_cast i j k z ζ hζ J₀ (fun a ha => (hmem a).1 (h₀ ha))
    have hp1 := ssum_cast i j k z ζ hζ J₁ (fun a ha => (hmem a).1 (h₁ ha))
    have hp2 := ssum_cast i j k z ζ hζ J₂ (fun a ha => (hmem a).1 (h₂ ha))
    have hM := hmode hpos'
    obtain ⟨a, ha, h0, h1, h2, hle⟩ := hM
      (decide (i ∈ J₀)) (decide (j ∈ J₀)) (decide (k ∈ J₀))
      (fun a ha' h1' => (hp0.1 a).1 (hadm₁ a ((hmem a).2 ha') h1'))
      (fun a hb => hadm₂ a ((hp0.1 a).2 hb))
      (by rw [hp0.2] at hlt₀; exact_mod_cast hlt₀)
      (decide (i ∈ J₁)) (decide (j ∈ J₁)) (decide (k ∈ J₁))
      (decide (i ∈ J₂)) (decide (j ∈ J₂)) (decide (k ∈ J₂))
      (by rw [hp1.2, hp0.2] at hlt₁; exact_mod_cast hlt₁)
      (by rw [hp2.2, hp0.2] at hlt₂; exact_mod_cast hlt₂)
      (fun h => hne (by rw [hp1.2, hp2.2, h]))
    refine ⟨a, (hmem a).2 ha, h0, h1, h2, ?_⟩
    rw [hζ a ha, hp0.2]
    exact_mod_cast hle

end CarrierSkel

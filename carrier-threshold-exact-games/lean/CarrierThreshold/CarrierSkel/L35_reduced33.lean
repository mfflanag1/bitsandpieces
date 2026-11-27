import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced
import CarrierThreshold.CarrierSkel.Data33
import CarrierThreshold.CarrierSkel.L29_card_le_three
import CarrierThreshold.CarrierSkel.L30_sel_eq_triple
import CarrierThreshold.CarrierSkel.L31_sound_dep
import CarrierThreshold.CarrierSkel.L32_sound_incons
import CarrierThreshold.CarrierSkel.L33_sound_sol
import CarrierThreshold.CarrierSkel.L34_ssum_cast

/-!
# Lemma L35: `reduced33`

Group: reduced. Difficulty guess: hard. Uses: `card_le_three` (L29_card_le_three), `sel_eq_triple` (L30_sel_eq_triple), `sound_dep` (L31_sound_dep), `sound_incons` (L32_sound_incons), `sound_sol` (L33_sound_sol), `ssum_cast` (L34_ssum_cast).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Reduced `3+3` classification (note.md Lemma 6, `(3,3)` bullet, l. 105): for an independent
family of outside traces with positive weights balancing `1_P`, no subset sum `h < 1` has two
distinct subset sums below it.

**Proof hint.** If `sel = ∅`, `heq 0` reads `0 = 1` (`c33`, `Matrix.cons_val_zero`). Otherwise `card_le_three`
and `sel_eq_triple` give `i ≤ j ≤ k` with `sel = {i, j, k}`. `table33_cover i j k` gives an
entry `e ∈ table33` with key `(i, j, k)` (`List.mem_map`), and `table33_good e` gives `Good33
e`. Case on the certificate (`obtain ⟨i', j', k', cert⟩ := e`, `cases cert`, `simp only
[Good33]`): `dep` → `sound_dep`; `incons` → `sound_incons`; `sol z` → `sound_sol` gives `ζ =
lget z` on `sel`, so `lget z > 0` on the support and `Mode1 (lget z) i j k` holds. `ssum_cast`
turns `∑ J₀, ∑ J₁, ∑ J₂` into casts of `ssum`; apply `Mode1` with the bits `decide (i ∈ Jₜ)`
etc. (`exact_mod_cast`). -/
theorem reduced33 (sel : Finset (Fin 8)) (ζ : Fin 8 → ℝ) (hpos : ∀ a ∈ sel, 0 < ζ a)
    (heq : ∀ r, ∑ a ∈ sel, ζ a * (vec33 a r : ℝ) = c33 r)
    (hind : ∀ y : Fin 8 → ℝ, (∀ r, ∑ a ∈ sel, y a * (vec33 a r : ℝ) = 0) → ∀ a ∈ sel, y a = 0)
    (J₀ J₁ J₂ : Finset (Fin 8)) (h₀ : J₀ ⊆ sel) (h₁ : J₁ ⊆ sel) (h₂ : J₂ ⊆ sel)
    (hlt₀ : ∑ a ∈ J₀, ζ a < 1) (hlt₁ : ∑ a ∈ J₁, ζ a < ∑ a ∈ J₀, ζ a)
    (hlt₂ : ∑ a ∈ J₂, ζ a < ∑ a ∈ J₀, ζ a) :
    ∑ a ∈ J₁, ζ a = ∑ a ∈ J₂, ζ a := by
  classical
  by_cases hsel : sel = ∅
  · exfalso
    have h0 := heq 0
    rw [hsel] at h0
    simp [c33] at h0
  have hne : sel.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsel
  obtain ⟨i, j, k, hij, hjk, hmem⟩ := sel_eq_triple sel hne (card_le_three vec33 sel hind)
  have hgood : ∃ c : Cert, Good33 (i, j, k, c) := by
    obtain ⟨e, he, hkey⟩ := List.mem_map.mp (table33_cover i j k hij hjk)
    obtain ⟨i', j', k', c⟩ := e
    simp only [Prod.mk.injEq] at hkey
    obtain ⟨h1, h2, h3⟩ := hkey
    subst h1 h2 h3
    exact ⟨c, table33_good _ he⟩
  obtain ⟨c, hc⟩ := hgood
  cases c with
  | dep y => exact (sound_dep vec33 i j k y hc sel hmem hind).elim
  | incons p => exact (sound_incons vec33 c33 i j k p hc sel hmem ζ heq).elim
  | sol z =>
    obtain ⟨hz, hmode⟩ := hc
    have hζ : ∀ a, inSel i j k a → ζ a = (lget z a : ℝ) := fun a ha =>
      sound_sol vec33 c33 i j k z hz sel hmem ζ heq hind a ((hmem a).2 ha)
    have hpos' : ∀ a, inSel i j k a → 0 < lget z a := fun a ha => by
      have h := hpos a ((hmem a).2 ha)
      rw [hζ a ha] at h
      exact_mod_cast h
    have key : ∀ J : Finset (Fin 8), J ⊆ sel → ∑ a ∈ J, ζ a
        = ((ssum (lget z) i j k (decide (i ∈ J)) (decide (j ∈ J)) (decide (k ∈ J)) : ℚ) : ℝ) :=
      fun J hJs => (ssum_cast i j k z ζ hζ J (fun a ha => (hmem a).1 (hJs ha))).2
    have hM := hmode hpos'
    have hq := hM (decide (i ∈ J₀)) (decide (j ∈ J₀)) (decide (k ∈ J₀))
      (decide (i ∈ J₁)) (decide (j ∈ J₁)) (decide (k ∈ J₁))
      (decide (i ∈ J₂)) (decide (j ∈ J₂)) (decide (k ∈ J₂))
    rw [key J₀ h₀] at hlt₀
    rw [key J₁ h₁, key J₀ h₀] at hlt₁
    rw [key J₂ h₂, key J₀ h₀] at hlt₂
    rw [key J₁ h₁, key J₂ h₂]
    have e1 := hq (by exact_mod_cast hlt₀) (by exact_mod_cast hlt₁) (by exact_mod_cast hlt₂)
    rw [e1]

end CarrierSkel

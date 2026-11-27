import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.DefsReduced
import CarrierThreshold.CarrierSkel.L10_cert_pos
import CarrierThreshold.CarrierSkel.L37_zero_floor
import CarrierThreshold.CarrierSkel.L38_levels_data
import CarrierThreshold.CarrierSkel.L39_heights_of_cert
import CarrierThreshold.CarrierSkel.L40_push_identity
import CarrierThreshold.CarrierSkel.L42_idx_injOn
import CarrierThreshold.CarrierSkel.L44_reduced_eq
import CarrierThreshold.CarrierSkel.L45_reduced_pos
import CarrierThreshold.CarrierSkel.L46_reduced_indep
import CarrierThreshold.CarrierSkel.L47_reduced_heights
import CarrierThreshold.CarrierSkel.L36_reduced42
import CarrierThreshold.CarrierSkel.L51_ker42
import CarrierThreshold.CarrierSkel.L52_sums42
import CarrierThreshold.CarrierSkel.L53_vec42_idx
import CarrierThreshold.CarrierSkel.L54_witness42

/-!
# Lemma L56: `case42_two`

Group: cases. Difficulty guess: hard. Uses: `cert_pos` (L10_cert_pos), `zero_floor` (L37_zero_floor), `levels_data` (L38_levels_data), `heights_of_cert` (L39_heights_of_cert), `push_identity` (L40_push_identity), `idx_injOn` (L42_idx_injOn), `reduced_eq` (L44_reduced_eq), `reduced_pos` (L45_reduced_pos), `reduced_indep` (L46_reduced_indep), `reduced_heights` (L47_reduced_heights), `reduced42` (L36_reduced42), `ker42` (L51_ker42), `sums42` (L52_sums42), `vec42_idx` (L53_vec42_idx), `witness42` (L54_witness42).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Lemma 6, `(4,2)` split with two zero floors (note.md l. 98–100, 106): an independent three-level
certificate contains a carrier coalition `Sᶜ ∪ C` with weight `≥ μ` (the coefficient `2` of
`1_456` in the exceptional collection, normalized by `μ = 1`).

**Proof hint.** As `case33`, with `z₁ ≠ z₂` from `Finset.card_eq_two` on `S.filter (wt · = 0)` (so every
zero-floor `j ∈ S` is `z₁` or `z₂`), `p₁ ≠ p₂` from `Sᶜ.card = 2`, and `idx = idx42 z₁ z₂ p₁
p₂`, `coef = coef42 z₁ z₂ p₁ p₂`, `c = c42` (`ker42`, `sums42`, `vec42_idx`). Take `J₀ = Jof idx
lam z₁`, `J₁, J₂` for `q₁, q₂` (`levels_data`). Admissibility: for `a = idx T` (`T` in the
support, `Finset.mem_image`), `vec42 a 0 = 1[z₁∈T] - 1[z₂∈T]` (`vec42_idx`), so `vec42 a 0 = 1 →
z₁ ∈ T → a ∈ J₀`, and `a ∈ J₀ → z₁ ∈ T → vec42 a 0 ≠ -1` (use `idx_injOn` to identify the
coalition). `reduced42` gives `a = idx T` with the `(±1,1,1)` pattern and `1 - (β-μ)/β ≤ ζ a =
lam T / β` (`zeta_idx`), i.e. `μ ≤ lam T`; `witness42` writes `T = Sᶜ ∪ C`. -/
theorem case42_two {S : Finset (Fin 6)} {s : Finset (Fin 6) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin 6) → ℝ} {wt : Fin 6 → ℝ} (hS : S.card = 4) (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ)
    (hc : IsCert S s γ μ lam wt) (hind : IndepCols S lam wt) (h3 : ThreeLevels S wt)
    (hZ : (S.filter fun i => wt i = 0).card = 2) :
    ∃ C ⊆ S, C.Nonempty ∧ C ≠ S ∧ μ ≤ lam (Sᶜ ∪ C) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; norm_num)
  obtain ⟨hμ, hμle⟩ := cert_pos hc hs hγ hSne
  obtain ⟨hlam, hwt, hwtS, ⟨β, hβ⟩, hcost⟩ := hc
  have hβpos : 0 < β := lt_of_lt_of_le hμ (hμle β hβ)
  have hβne : β ≠ 0 := hβpos.ne'
  obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ
  have hzmem : ∀ z ∈ ({z₁, z₂} : Finset (Fin 6)), z ∈ S ∧ wt z = 0 := by
    intro z hz
    rw [← hZeq] at hz
    exact Finset.mem_filter.mp hz
  have hz₁ := hzmem z₁ (by simp)
  have hz₂ := hzmem z₂ (by simp)
  have hz : ∀ j ∈ S, wt j = 0 → j = z₁ ∨ j = z₂ := by
    intro j hj hw
    have h : j ∈ S.filter (fun i => wt i = 0) := Finset.mem_filter.mpr ⟨hj, hw⟩
    rw [hZeq] at h
    simpa using h
  obtain ⟨q₁, hq₁S, q₂, hq₂S, hq₁pos, hq₂pos, hqne⟩ := levels_data hwt h3
  have hcompl : Sᶜ.card = 2 := by simp [Finset.card_compl, hS]
  obtain ⟨p₁, p₂, hp12, hcs⟩ := Finset.card_eq_two.mp hcompl
  have hp : ∀ j, j ∉ S ↔ j = p₁ ∨ j = p₂ := by
    intro j
    have h := Finset.ext_iff.mp hcs j
    simpa using h
  have hker := ker42 hp hz
  obtain ⟨hs1, hs2, hs3⟩ := sums42 hp hz₁.1 hz₂.1 hwtS hz₁.2 hz₂.2
  have hvec := vec42_idx z₁ z₂ p₁ p₂
  have hinj := idx_injOn hind (coef42 z₁ z₂ p₁ p₂) hker vec42 (idx42 z₁ z₂ p₁ p₂) hvec
  have hpush := push_identity hβ (coef42 z₁ z₂ p₁ p₂) c42 hs1 hs2 hs3
  have hred := reduced_eq hβne (coef42 z₁ z₂ p₁ p₂) vec42 (idx42 z₁ z₂ p₁ p₂) hvec c42 hpush
  have hpos := reduced_pos hβpos hlam (idx42 z₁ z₂ p₁ p₂)
  have hind' := reduced_indep hind (coef42 z₁ z₂ p₁ p₂) hker vec42 (idx42 z₁ z₂ p₁ p₂) hvec hinj
  have hh : ∀ j, ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam j, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a =
      (β - μ * ind S j - wt j) / β := fun j => by
    rw [(reduced_heights (idx42 z₁ z₂ p₁ p₂) lam β hinj j).2, heights_of_cert hβ j]
  have hsub : ∀ j, Jof (idx42 z₁ z₂ p₁ p₂) lam j ⊆ selOf (idx42 z₁ z₂ p₁ p₂) lam := fun j =>
    (reduced_heights (idx42 z₁ z₂ p₁ p₂) lam β hinj j).1
  have hind1 : ind S z₁ = 1 := by simp [ind, hz₁.1]
  have hq₁1 : ind S q₁ = 1 := by simp [ind, hq₁S]
  have hq₂1 : ind S q₂ = 1 := by simp [ind, hq₂S]
  have hv0 : ∀ T : Finset (Fin 6), ((vec42 (idx42 z₁ z₂ p₁ p₂ T) 0 : ℤ) : ℝ) =
      (if z₁ ∈ T then 1 else 0) - (if z₂ ∈ T then 1 else 0) := by
    intro T
    rw [hvec T 0]
    simp [coef42, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hadm₁ : ∀ a ∈ selOf (idx42 z₁ z₂ p₁ p₂) lam, vec42 a 0 = 1 →
      a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam z₁ := by
    intro a ha h1
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
    have hzT : z₁ ∈ T := by
      by_contra hn
      have h := hv0 T
      rw [h1] at h
      split_ifs at h with h1' h2' <;> first | exact hn h1' | norm_num at h
    exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hzT⟩, rfl⟩
  have hadm₂ : ∀ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam z₁, vec42 a 0 ≠ -1 := by
    intro a ha h
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
    have hzT := (Finset.mem_filter.mp hT).2
    have h' := hv0 T
    rw [h] at h'
    split_ifs at h' <;> norm_num [hzT] at h'
  have hlt₀ : ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam z₁, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a < 1 := by
    rw [hh z₁, hind1, hz₁.2, div_lt_one hβpos]
    linarith
  have hlt₁ : ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam q₁, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a <
      ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam z₁, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a := by
    rw [hh q₁, hh z₁, hq₁1, hind1, hz₁.2]
    apply div_lt_div_of_pos_right _ hβpos
    linarith
  have hlt₂ : ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam q₂, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a <
      ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam z₁, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a := by
    rw [hh q₂, hh z₁, hq₂1, hind1, hz₁.2]
    apply div_lt_div_of_pos_right _ hβpos
    linarith
  have hne' : ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam q₁, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a ≠
      ∑ a ∈ Jof (idx42 z₁ z₂ p₁ p₂) lam q₂, zetaOf (idx42 z₁ z₂ p₁ p₂) lam β a := by
    rw [hh q₁, hh q₂, hq₁1, hq₂1]
    intro h
    exact hqne (by linarith [(div_left_inj' hβne).mp h])
  obtain ⟨a, ha, h0, h1, h2, hζ⟩ := reduced42 (selOf (idx42 z₁ z₂ p₁ p₂) lam)
    (zetaOf (idx42 z₁ z₂ p₁ p₂) lam β) hpos hred hind'
    (Jof (idx42 z₁ z₂ p₁ p₂) lam z₁) (Jof (idx42 z₁ z₂ p₁ p₂) lam q₁)
    (Jof (idx42 z₁ z₂ p₁ p₂) lam q₂) (hsub z₁) (hsub q₁) (hsub q₂) hadm₁ hadm₂
    hlt₀ hlt₁ hlt₂ hne'
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
  rw [zeta_idx _ lam β hinj T hT, hh z₁, hind1, hz₁.2] at hζ
  have hμT : μ ≤ lam T := by
    have h3' := mul_le_mul_of_nonneg_right hζ hβpos.le
    have e1 : (1 - (β - μ * 1 - 0) / β) * β = μ := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hβne]
      ring
    have e2 : lam T / β * β = lam T := div_mul_cancel₀ _ hβne
    linarith
  obtain ⟨C, hCS, hCne, hCS', hT'⟩ := witness42 hp hz₁.1 hz₂.1 T h0 h1 h2
  exact ⟨C, hCS, hCne, hCS', by rw [hT']; exact hμT⟩

end CarrierSkel

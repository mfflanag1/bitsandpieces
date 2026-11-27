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

/-!
# Lemma L57: `case42_one`

Group: cases. Difficulty guess: hard. Uses: `cert_pos` (L10_cert_pos), `zero_floor` (L37_zero_floor), `levels_data` (L38_levels_data), `heights_of_cert` (L39_heights_of_cert), `push_identity` (L40_push_identity), `idx_injOn` (L42_idx_injOn), `reduced_eq` (L44_reduced_eq), `reduced_pos` (L45_reduced_pos), `reduced_indep` (L46_reduced_indep), `reduced_heights` (L47_reduced_heights), `reduced42` (L36_reduced42), `ker42` (L51_ker42), `sums42` (L52_sums42), `vec42_idx` (L53_vec42_idx).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Lemma 6, `(4,2)` split with one zero floor (`q = 3`, note.md l. 106: excluded).

**Proof hint.** As `case42_two` with `z₁ = z₂ = z` (the unique zero floor, `Finset.card_eq_one`): then every
`vec42 (idx42 z z p₁ p₂ T) 0 = 0` (`vec42_idx`, `sub_self`), the admissibility hypotheses of
`reduced42` are vacuous, and its conclusion `vec42 a 0 ≠ 0` for some `a ∈ selOf` is impossible. -/
theorem case42_one {S : Finset (Fin 6)} {s : Finset (Fin 6) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin 6) → ℝ} {wt : Fin 6 → ℝ} (hS : S.card = 4) (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ)
    (hc : IsCert S s γ μ lam wt) (hind : IndepCols S lam wt) (h3 : ThreeLevels S wt)
    (hZ : (S.filter fun i => wt i = 0).card = 1) : False := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; norm_num)
  obtain ⟨hμ, hμle⟩ := cert_pos hc hs hγ hSne
  obtain ⟨hlam, hwt, hwtS, ⟨β, hβ⟩, hcost⟩ := hc
  have hβpos : 0 < β := lt_of_lt_of_le hμ (hμle β hβ)
  have hβne : β ≠ 0 := hβpos.ne'
  obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp hZ
  have hzmem : z ∈ S ∧ wt z = 0 := by
    have h : z ∈ S.filter (fun i => wt i = 0) := by rw [hZeq]; simp
    exact Finset.mem_filter.mp h
  have hz : ∀ j ∈ S, wt j = 0 → j = z ∨ j = z := by
    intro j hj hw
    have h : j ∈ S.filter (fun i => wt i = 0) := Finset.mem_filter.mpr ⟨hj, hw⟩
    rw [hZeq] at h
    exact Or.inl (by simpa using h)
  obtain ⟨q₁, hq₁S, q₂, hq₂S, hq₁pos, hq₂pos, hqne⟩ := levels_data hwt h3
  have hcompl : Sᶜ.card = 2 := by simp [Finset.card_compl, hS]
  obtain ⟨p₁, p₂, hp12, hcs⟩ := Finset.card_eq_two.mp hcompl
  have hp : ∀ j, j ∉ S ↔ j = p₁ ∨ j = p₂ := by
    intro j
    have h := Finset.ext_iff.mp hcs j
    simpa using h
  have hker := ker42 hp hz
  obtain ⟨hs1, hs2, hs3⟩ := sums42 hp hzmem.1 hzmem.1 hwtS hzmem.2 hzmem.2
  have hvec := vec42_idx z z p₁ p₂
  have hinj := idx_injOn hind (coef42 z z p₁ p₂) hker vec42 (idx42 z z p₁ p₂) hvec
  have hpush := push_identity hβ (coef42 z z p₁ p₂) c42 hs1 hs2 hs3
  have hred := reduced_eq hβne (coef42 z z p₁ p₂) vec42 (idx42 z z p₁ p₂) hvec c42 hpush
  have hpos := reduced_pos hβpos hlam (idx42 z z p₁ p₂)
  have hind' := reduced_indep hind (coef42 z z p₁ p₂) hker vec42 (idx42 z z p₁ p₂) hvec hinj
  have hh : ∀ j, ∑ a ∈ Jof (idx42 z z p₁ p₂) lam j, zetaOf (idx42 z z p₁ p₂) lam β a =
      (β - μ * ind S j - wt j) / β := fun j => by
    rw [(reduced_heights (idx42 z z p₁ p₂) lam β hinj j).2, heights_of_cert hβ j]
  have hsub : ∀ j, Jof (idx42 z z p₁ p₂) lam j ⊆ selOf (idx42 z z p₁ p₂) lam := fun j =>
    (reduced_heights (idx42 z z p₁ p₂) lam β hinj j).1
  have hind1 : ind S z = 1 := by simp [ind, hzmem.1]
  have hq₁1 : ind S q₁ = 1 := by simp [ind, hq₁S]
  have hq₂1 : ind S q₂ = 1 := by simp [ind, hq₂S]
  -- every column has vec42 entry 0 equal to zero: the two z-coefficients cancel
  have hv0 : ∀ T : Finset (Fin 6), ((vec42 (idx42 z z p₁ p₂ T) 0 : ℤ) : ℝ) = 0 := by
    intro T
    rw [hvec T 0]
    simp [coef42, Finset.sum_sub_distrib]
  have hadm₁ : ∀ a ∈ selOf (idx42 z z p₁ p₂) lam, vec42 a 0 = 1 →
      a ∈ Jof (idx42 z z p₁ p₂) lam z := by
    intro a ha h1
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ha
    have h := hv0 T
    rw [h1] at h
    norm_num at h
  have hadm₂ : ∀ a ∈ Jof (idx42 z z p₁ p₂) lam z, vec42 a 0 ≠ -1 := by
    intro a ha h
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ha
    have h' := hv0 T
    rw [h] at h'
    norm_num at h'
  have hlt₀ : ∑ a ∈ Jof (idx42 z z p₁ p₂) lam z, zetaOf (idx42 z z p₁ p₂) lam β a < 1 := by
    rw [hh z, hind1, hzmem.2, div_lt_one hβpos]
    linarith
  have hlt₁ : ∑ a ∈ Jof (idx42 z z p₁ p₂) lam q₁, zetaOf (idx42 z z p₁ p₂) lam β a <
      ∑ a ∈ Jof (idx42 z z p₁ p₂) lam z, zetaOf (idx42 z z p₁ p₂) lam β a := by
    rw [hh q₁, hh z, hq₁1, hind1, hzmem.2]
    apply div_lt_div_of_pos_right _ hβpos
    linarith
  have hlt₂ : ∑ a ∈ Jof (idx42 z z p₁ p₂) lam q₂, zetaOf (idx42 z z p₁ p₂) lam β a <
      ∑ a ∈ Jof (idx42 z z p₁ p₂) lam z, zetaOf (idx42 z z p₁ p₂) lam β a := by
    rw [hh q₂, hh z, hq₂1, hind1, hzmem.2]
    apply div_lt_div_of_pos_right _ hβpos
    linarith
  have hne' : ∑ a ∈ Jof (idx42 z z p₁ p₂) lam q₁, zetaOf (idx42 z z p₁ p₂) lam β a ≠
      ∑ a ∈ Jof (idx42 z z p₁ p₂) lam q₂, zetaOf (idx42 z z p₁ p₂) lam β a := by
    rw [hh q₁, hh q₂, hq₁1, hq₂1]
    intro h
    exact hqne (by linarith [(div_left_inj' hβne).mp h])
  obtain ⟨a, ha, h0, -, -, -⟩ := reduced42 (selOf (idx42 z z p₁ p₂) lam)
    (zetaOf (idx42 z z p₁ p₂) lam β) hpos hred hind'
    (Jof (idx42 z z p₁ p₂) lam z) (Jof (idx42 z z p₁ p₂) lam q₁)
    (Jof (idx42 z z p₁ p₂) lam q₂) (hsub z) (hsub q₁) (hsub q₂) hadm₁ hadm₂
    hlt₀ hlt₁ hlt₂ hne'
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ha
  apply h0
  have h := hv0 T
  exact_mod_cast h

end CarrierSkel

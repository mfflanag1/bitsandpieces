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
import CarrierThreshold.CarrierSkel.L35_reduced33
import CarrierThreshold.CarrierSkel.L48_ker33
import CarrierThreshold.CarrierSkel.L49_sums33
import CarrierThreshold.CarrierSkel.L50_vec33_idx

/-!
# Lemma L55: `case33`

Group: cases. Difficulty guess: hard. Uses: `cert_pos` (L10_cert_pos), `zero_floor` (L37_zero_floor), `levels_data` (L38_levels_data), `heights_of_cert` (L39_heights_of_cert), `push_identity` (L40_push_identity), `idx_injOn` (L42_idx_injOn), `reduced_eq` (L44_reduced_eq), `reduced_pos` (L45_reduced_pos), `reduced_indep` (L46_reduced_indep), `reduced_heights` (L47_reduced_heights), `reduced33` (L35_reduced33), `ker33` (L48_ker33), `sums33` (L49_sums33), `vec33_idx` (L50_vec33_idx).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Lemma 6, `(3,3)` split (note.md l. 98, 105): there is no independent three-level certificate.

**Proof hint.** Unpack `hc` (`obtain ⟨hlam, hwt, hwtS, ⟨β, hβ⟩, hcost⟩ := hc`); `cert_pos` gives `0 < μ ≤ β`.
`zero_floor` gives `z ∈ S`, `wt z = 0`; `levels_data` gives `q₁ q₂ ∈ S` with distinct positive
floors; as `S.card = 3`, `S = {z, q₁, q₂}`, so `∀ j ∈ S, wt j = 0 → j = z`. `Sᶜ.card = 3`
(`Finset.card_compl`) gives `p` (`Finset.card_eq_three`, `p = ![x, y, w]`) with `hp : ∀ j, j ∉ S
↔ j = p 0 ∨ j = p 1 ∨ j = p 2`. Let `idx = idx33 p`, `coef = coef33 p`: `ker33`, `sums33`,
`vec33_idx`, `push_identity` (with `c33`), then `idx_injOn`, `reduced_eq`, `reduced_pos`,
`reduced_indep` give the hypotheses of `reduced33` for `sel = selOf idx lam`, `ζ = zetaOf idx
lam β`. With `Jₜ = Jof idx lam (z, q₁, q₂)`, `reduced_heights` and `heights_of_cert` give `∑ J₀
= (β - μ)/β < 1` and `∑ Jₜ = (β - μ - wt qₜ)/β < ∑ J₀` (`div_lt_div_of_pos_right`,
`div_lt_one`). `reduced33` forces `wt q₁ = wt q₂`: contradiction. -/
theorem case33 {S : Finset (Fin 6)} {s : Finset (Fin 6) → ℝ} {γ μ : ℝ}
    {lam : Finset (Fin 6) → ℝ} {wt : Fin 6 → ℝ} (hS : S.card = 3) (hs : ∀ T, 0 ≤ s T) (hγ : 0 < γ)
    (hc : IsCert S s γ μ lam wt) (hind : IndepCols S lam wt) (h3 : ThreeLevels S wt) : False := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; norm_num)
  obtain ⟨hμ, hμle⟩ := cert_pos hc hs hγ hSne
  obtain ⟨hlam, hwt, hwtS, ⟨β, hβ⟩, hcost⟩ := hc
  have hβpos : 0 < β := lt_of_lt_of_le hμ (hμle β hβ)
  have hβne : β ≠ 0 := hβpos.ne'
  obtain ⟨z, hzS, hz0⟩ := zero_floor hind hSne
  obtain ⟨q₁, hq₁S, q₂, hq₂S, hq₁pos, hq₂pos, hne⟩ := levels_data hwt h3
  have hzq₁ : z ≠ q₁ := fun h => by rw [h] at hz0; linarith
  have hzq₂ : z ≠ q₂ := fun h => by rw [h] at hz0; linarith
  have hq12 : q₁ ≠ q₂ := fun h => hne (by rw [h])
  have hSeq : S = {z, q₁, q₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hS, Finset.card_eq_three.mpr ⟨z, q₁, q₂, hzq₁, hzq₂, hq12, rfl⟩]
  have hz : ∀ j ∈ S, wt j = 0 → j = z := by
    intro j hj hw
    rw [hSeq] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rfl
    · linarith
    · linarith
  have hcompl : Sᶜ.card = 3 := by simp [Finset.card_compl, hS]
  obtain ⟨x, y, w, hxy, hxw, hyw, hcs⟩ := Finset.card_eq_three.mp hcompl
  let p : Fin 3 → Fin 6 := ![x, y, w]
  have hp : ∀ j, j ∉ S ↔ j = p 0 ∨ j = p 1 ∨ j = p 2 := by
    intro j
    have h := Finset.ext_iff.mp hcs j
    simpa [p] using h
  have hker := ker33 hp hz
  obtain ⟨hs1, hs2, hs3⟩ := sums33 hp hwtS
  have hvec := vec33_idx p
  have hinj := idx_injOn hind (coef33 p) hker vec33 (idx33 p) hvec
  have hpush := push_identity hβ (coef33 p) c33 hs1 hs2 hs3
  have hred := reduced_eq hβne (coef33 p) vec33 (idx33 p) hvec c33 hpush
  have hpos := reduced_pos hβpos hlam (idx33 p)
  have hind' := reduced_indep hind (coef33 p) hker vec33 (idx33 p) hvec hinj
  have hh : ∀ j, ∑ a ∈ Jof (idx33 p) lam j, zetaOf (idx33 p) lam β a =
      (β - μ * ind S j - wt j) / β := fun j => by
    rw [(reduced_heights (idx33 p) lam β hinj j).2, heights_of_cert hβ j]
  have hsub : ∀ j, Jof (idx33 p) lam j ⊆ selOf (idx33 p) lam := fun j =>
    (reduced_heights (idx33 p) lam β hinj j).1
  have hz1 : ind S z = 1 := by simp [ind, hzS]
  have hq₁1 : ind S q₁ = 1 := by simp [ind, hq₁S]
  have hq₂1 : ind S q₂ = 1 := by simp [ind, hq₂S]
  have hlt₀ : ∑ a ∈ Jof (idx33 p) lam z, zetaOf (idx33 p) lam β a < 1 := by
    rw [hh z, hz1, hz0, div_lt_one hβpos]
    linarith
  have hlt₁ : ∑ a ∈ Jof (idx33 p) lam q₁, zetaOf (idx33 p) lam β a <
      ∑ a ∈ Jof (idx33 p) lam z, zetaOf (idx33 p) lam β a := by
    rw [hh q₁, hh z, hq₁1, hz1, hz0]
    apply div_lt_div_of_pos_right _ hβpos
    linarith
  have hlt₂ : ∑ a ∈ Jof (idx33 p) lam q₂, zetaOf (idx33 p) lam β a <
      ∑ a ∈ Jof (idx33 p) lam z, zetaOf (idx33 p) lam β a := by
    rw [hh q₂, hh z, hq₂1, hz1, hz0]
    apply div_lt_div_of_pos_right _ hβpos
    linarith
  have key := reduced33 (selOf (idx33 p) lam) (zetaOf (idx33 p) lam β) hpos hred hind'
    (Jof (idx33 p) lam z) (Jof (idx33 p) lam q₁) (Jof (idx33 p) lam q₂)
    (hsub z) (hsub q₁) (hsub q₂) hlt₀ hlt₁ hlt₂
  rw [hh q₁, hh q₂, hq₁1, hq₂1] at key
  have heq : wt q₁ = wt q₂ := by
    have := (div_left_inj' hβne).mp key
    linarith
  exact hne heq

end CarrierSkel

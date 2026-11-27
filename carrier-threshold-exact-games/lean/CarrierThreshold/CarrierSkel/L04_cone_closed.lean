import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.L02_cone_caratheodory
import CarrierThreshold.CarrierSkel.L03_cone_indep_closed

/-!
# Lemma L04: `cone_closed`

Group: farkas. Difficulty guess: medium. Uses: `cone_caratheodory` (L02_cone_caratheodory), `cone_indep_closed` (L03_cone_indep_closed).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Finitely generated cones are closed.

**Proof hint.** Classical. For `J : Finset κ` let `F J` be the set of `cone_indep_closed` if `J` satisfies its
independence hypothesis and `∅` otherwise; each `F J` is closed. Show `coneOf A = ⋃ J : Finset
κ, F J` and use `isClosed_iUnion_of_finite`. `⊇` is immediate (forget `k ∉ J → c k = 0`). `⊆`:
for `b = ∑ c A`, `cone_caratheodory` gives `c'`; take `J = univ.filter (fun k => c' k ≠ 0)`;
then `k ∉ J → c' k = 0` and the independence clause of `cone_caratheodory` is exactly the
hypothesis of `cone_indep_closed` for this `J`. -/
theorem cone_closed {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) : IsClosed (coneOf A) := by
  classical
  let F : Finset κ → Set (ι → ℝ) := fun J =>
    if (∀ y : κ → ℝ, (∀ k, k ∉ J → y k = 0) → (∀ i, ∑ k, y k * A k i = 0) → ∀ k, y k = 0)
    then {b : ι → ℝ | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k, k ∉ J → c k = 0) ∧
      ∀ i, ∑ k, c k * A k i = b i}
    else ∅
  have hF : ∀ J, IsClosed (F J) := by
    intro J
    simp only [F]
    split_ifs with h
    · exact cone_indep_closed A J h
    · exact isClosed_empty
  have heq : coneOf A = ⋃ J : Finset κ, F J := by
    ext b
    simp only [coneOf, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc, hb⟩
      obtain ⟨c', h0, hs, hind⟩ := cone_caratheodory A c hc
      refine ⟨univ.filter fun k => c' k ≠ 0, ?_⟩
      have hJ : ∀ y : κ → ℝ, (∀ k, k ∉ univ.filter (fun k => c' k ≠ 0) → y k = 0) →
          (∀ i, ∑ k, y k * A k i = 0) → ∀ k, y k = 0 :=
        fun y hy hsum => hind y (fun k hk => hy k (by simp [hk])) hsum
      simp only [F, if_pos hJ]
      exact ⟨c', h0, fun k hk => by simpa using hk, fun i => (hs i).trans (hb i)⟩
    · rintro ⟨J, hb⟩
      simp only [F] at hb
      split_ifs at hb with hJ
      · obtain ⟨c, hc, _, hcb⟩ := hb
        exact ⟨c, hc, hcb⟩
      · simp at hb
  rw [heq]
  exact isClosed_iUnion_of_finite fun J => hF J

end CarrierSkel

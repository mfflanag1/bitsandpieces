import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Lemma L29: `card_le_three`

Group: reduced. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- An independent family of vectors in `ℝ^3` has at most three members (bounds the residual
support, note.md l. 104).

**Proof hint.** The family `v : sel → (Fin 3 → ℝ)`, `v a = fun r => (vec a r : ℝ)`, is linearly independent
(`Fintype.linearIndependent_iff`: given `g` with `∑ g a • v a = 0`, apply `hind` to `y b = if h
: b ∈ sel then g ⟨b, h⟩ else 0`, using `Finset.sum_coe_sort`/`Finset.sum_attach` and `funext` on
coordinates). Then `LinearIndependent.fintype_card_le_finrank` with `Module.finrank_fin_fun` and
`Fintype.card_coe`. -/
theorem card_le_three {L : ℕ} (vec : Fin L → Fin 3 → ℤ) (sel : Finset (Fin L))
    (hind : ∀ y : Fin L → ℝ, (∀ r, ∑ a ∈ sel, y a * (vec a r : ℝ) = 0) → ∀ a ∈ sel, y a = 0) :
    sel.card ≤ 3 := by
  classical
  let φ : (↥sel → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun y r => ∑ a : ↥sel, y a * (vec a r : ℝ)
      map_add' := fun y y' => by
        funext r
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext r
        simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hY : ∀ r, ∑ a ∈ sel, (fun b : Fin L => if h : b ∈ sel then y ⟨b, h⟩ else 0) a
        * (vec a r : ℝ) = 0 := by
      intro r
      have h : ∑ a : ↥sel, y a * (vec a r : ℝ) = 0 := congrFun hy r
      refine Eq.trans ?_ h
      rw [← Finset.sum_coe_sort sel]
      exact Finset.sum_congr rfl fun a _ => by simp [a.2]
    funext a
    have h1 := hind (fun b : Fin L => if h : b ∈ sel then y ⟨b, h⟩ else 0) hY a.1 a.2
    simpa [a.2] using h1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

end CarrierSkel

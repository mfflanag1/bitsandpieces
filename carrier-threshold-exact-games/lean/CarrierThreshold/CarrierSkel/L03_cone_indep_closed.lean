import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L03: `cone_indep_closed`

Group: farkas. Difficulty guess: hard. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- The cone spanned by a linearly independent set `J` of generators is closed.

**Proof hint.** Let `Lm : (J → ℝ) →ₗ[ℝ] (ι → ℝ)`, `Lm c = fun i => ∑ k : J, c k * A k i` (build with
`LinearMap.mk`, or as `∑ k : J, (LinearMap.proj k).smulRight (A k)`). It is injective: extend
`c` by zero to `κ` (`fun k => if h : k ∈ J then c ⟨k, h⟩ else 0`), rewrite sums with
`Finset.sum_subtype`/`Finset.sum_coe_sort`, and apply `hJ`. Then
`LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)` is a closed
embedding, so it maps the closed orthant `{c | ∀ k, 0 ≤ c k}` (`isClosed_iInter`, `isClosed_le
continuous_const (continuous_apply _)`) to a closed set
(`Topology.IsClosedEmbedding.isClosedMap`). Show the displayed set equals that image (restrict /
extend by zero). -/
theorem cone_indep_closed {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) (J : Finset κ)
    (hJ : ∀ y : κ → ℝ, (∀ k, k ∉ J → y k = 0) → (∀ i, ∑ k, y k * A k i = 0) → ∀ k, y k = 0) :
    IsClosed {b : ι → ℝ | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k, k ∉ J → c k = 0) ∧
      ∀ i, ∑ k, c k * A k i = b i} := by
  classical
  -- sums over κ of vectors supported in J are sums over the subtype J
  have hres : ∀ c : κ → ℝ, (∀ k, k ∉ J → c k = 0) → ∀ i,
      ∑ k, c k * A k i = ∑ j : J, c j * A j i := by
    intro c hc i
    have h1 : ∑ k ∈ J, c k * A k i = ∑ k, c k * A k i :=
      Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by simp [hc k hk])
    rw [← h1]
    exact (Finset.sum_coe_sort J (fun k => c k * A k i)).symm
  let Lm : (J → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c i => ∑ j : J, c j * A j i
      map_add' := fun c d => funext fun i => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => funext fun i => by simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective Lm := by
    refine (injective_iff_map_eq_zero Lm).mpr fun c hc => ?_
    have hc' : ∀ i, ∑ j : J, c j * A j i = 0 := fun i => congrFun hc i
    have hsupp : ∀ k, k ∉ J → (if h : k ∈ J then c ⟨k, h⟩ else 0) = 0 := fun k hk => by
      simp [hk]
    have hsum' : ∀ i, ∑ k, (if h : k ∈ J then c ⟨k, h⟩ else 0) * A k i = 0 := by
      intro i
      refine (hres (fun k => if h : k ∈ J then c ⟨k, h⟩ else 0) hsupp i).trans ?_
      simpa using hc' i
    have hall := hJ (fun k => if h : k ∈ J then c ⟨k, h⟩ else 0) hsupp hsum'
    funext j
    simpa [j.2] using hall j
  have hK : IsClosed {c : J → ℝ | ∀ j, 0 ≤ c j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have hclosed := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isClosedMap _ hK
  have heq : {b : ι → ℝ | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k, k ∉ J → c k = 0) ∧
      ∀ i, ∑ k, c k * A k i = b i} = Lm '' {c : J → ℝ | ∀ j, 0 ≤ c j} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨c, hc, hsupp, hsum⟩
      refine ⟨fun j => c j, fun j => hc j, funext fun i => ?_⟩
      show ∑ j : J, c j * A j i = b i
      rw [← hres c hsupp i]
      exact hsum i
    · rintro ⟨c, hc, hb⟩
      refine ⟨fun k => if h : k ∈ J then c ⟨k, h⟩ else 0, ?_, ?_, ?_⟩
      · intro k
        by_cases h : k ∈ J
        · simp only [dif_pos h]; exact hc _
        · simp only [dif_neg h]; exact le_refl _
      · intro k hk
        simp [hk]
      · intro i
        refine (hres (fun k => if h : k ∈ J then c ⟨k, h⟩ else 0) (fun k hk => by simp [hk]) i).trans ?_
        have := congrFun hb i
        simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk] at this
        simpa using this
  rw [heq]
  exact hclosed

end CarrierSkel

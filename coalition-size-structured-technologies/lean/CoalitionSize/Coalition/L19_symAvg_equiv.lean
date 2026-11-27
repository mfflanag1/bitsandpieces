import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L02_coll_inv
import CoalitionSize.Coalition.L03_coll_one_mul
import CoalitionSize.Coalition.L18_ract_mul

/-!
# Coalition skeleton lemma L19: `symAvg_equiv`

Group: sym. Difficulty guess: medium. Uses: coll_inv, coll_one_mul, ract_mul.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L19_symAvg_equiv.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

set_option linter.constructorNameAsVariable false

set_option maxHeartbeats 1000000 in
/-- P9 Lemma 5.2, third part: the averaged rule is invariant under every collineation and owner permutation (the `equiv` field of `FanoK3.Admissible`).

**Proof hint.** `unfold symAvg`, `congr 1`, rewrite the summand with `ract_mul`, then reindex `symGroup` by `(g, σ) ↦ (g * h, τ * σ)` with `Finset.sum_nbij'` (inverse `(g, σ) ↦ (g * h⁻¹, τ⁻¹ * σ)`; membership via `coll_one_mul.2` and `coll_inv hh`; `mul_inv_cancel_right`, `inv_mul_cancel_left`). -/
theorem symAvg_equiv (y : RProfile → Fin 5 → ℝ) {h : Equiv.Perm (Fin 7)} (hh : FanoK3.IsColl h)
    (τ : Equiv.Perm (Fin 5)) (b : RProfile) (i : Fin 5) :
    symAvg y (ract h τ b) (τ.symm i) = symAvg y b i := by
  have hk1 : ∀ p : Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5),
      ract p.1 p.2 (ract h τ b) = ract (p.1 * h) (τ * p.2) b :=
    fun p => (ract_mul p.1 h p.2 τ b i).1
  have hk2 : ∀ p : Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5),
      p.2.symm (τ.symm i) = (τ * p.2).symm i :=
    fun p => (ract_mul p.1 h p.2 τ b i).2
  unfold symAvg
  simp only [hk1, hk2]
  refine congrArg (fun t : ℝ => (symGroup.card : ℝ)⁻¹ * t) ?_
  refine Finset.sum_nbij' (fun p => (p.1 * h, τ * p.2)) (fun q => (q.1 * h⁻¹, τ⁻¹ * q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h1 : FanoK3.IsColl p.1 := by
      simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      exact hp
    simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact coll_one_mul.2 _ _ h1 hh
  · intro q hq
    have h1 : FanoK3.IsColl q.1 := by
      simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
      exact hq
    simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact coll_one_mul.2 _ _ h1 (coll_inv hh)
  · intro p _
    simp
  · intro q _
    simp
  · intro p _
    rfl

end Coalition

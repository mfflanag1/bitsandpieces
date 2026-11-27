import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L66: `maxFlow_spec`

Group: dag. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Basic facts on `maxFlow` for nonnegative capacities: the set of flow values is nonempty (zero flow) and bounded above by the total capacity, so `maxFlow` is its least upper bound.

**Proof hint.** Zero flow: all constraints hold (`cap ≥ 0`). Bound: `flowVal ≤ Σ_{tl e = s} f e ≤ Σ_e cap e` (`f ≥ 0`, `sum_le_sum_of_subset_of_nonneg`, `f ≤ cap`). Then `le_csSup` and `csSup_le`. -/
theorem maxFlow_spec {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (tl hd : E → V)
    (s t : V) (cap : E → ℝ) (hcap : ∀ e, 0 ≤ cap e) (S : Finset E) :
    (∀ f, IsFlowOn tl hd s t cap S f → flowVal tl hd s f ≤ maxFlow tl hd s t cap S) ∧
      (∀ x, (∀ f, IsFlowOn tl hd s t cap S f → flowVal tl hd s f ≤ x) →
        maxFlow tl hd s t cap S ≤ x) := by
  unfold maxFlow
  have hbdd : BddAbove {x | ∃ f, IsFlowOn tl hd s t cap S f ∧ flowVal tl hd s f = x} := by
    refine ⟨∑ e, cap e, ?_⟩
    rintro x ⟨f, hf, rfl⟩
    unfold flowVal
    have h1 : ∑ e ∈ univ.filter (fun e => tl e = s), f e ≤ ∑ e, cap e :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hf.nonneg e)).trans
        (sum_le_sum fun e _ => hf.le_cap e)
    have h2 : 0 ≤ ∑ e ∈ univ.filter (fun e => hd e = s), f e :=
      sum_nonneg fun e _ => hf.nonneg e
    linarith
  have hzero : IsFlowOn tl hd s t cap S (fun _ => 0) :=
    { nonneg := fun _ => le_rfl
      le_cap := fun e => hcap e
      off := fun _ _ => rfl
      cons := fun _ _ _ => by simp }
  have hne : ({x | ∃ f, IsFlowOn tl hd s t cap S f ∧ flowVal tl hd s f = x} : Set ℝ).Nonempty :=
    ⟨flowVal tl hd s (fun _ => 0), fun _ => 0, hzero, rfl⟩
  constructor
  · intro f hf
    exact le_csSup hbdd ⟨f, hf, rfl⟩
  · intro x hx
    apply csSup_le hne
    rintro y ⟨f, hf, rfl⟩
    exact hx f hf

end Withholding.Skel

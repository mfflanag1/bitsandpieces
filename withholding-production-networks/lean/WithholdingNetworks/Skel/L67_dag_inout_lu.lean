import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L67: `dag_inout_lu`

Group: dag. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Edges into and out of the vertices `l_σ` and `u_j` of module `i`.

**Proof hint.** Each filtered sum runs over the edges with the given head/tail. Rewrite the sum over `DE k m R = Fin k × ME m R` (`Fintype.sum_prod_type`) and over the constructors of `ME` (enumerate with `Finset.sum_eq_single`/`Finset.sum_filter` and `ME` case analysis, `simp [dtl, dhd]`). Alternatively prove `univ.filter (fun e => dhd e = v) = image ...` with `Finset.ext` and `sum_image`. -/
theorem dag_inout_lu {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (σ : Fin R) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.l σ)), f e = f (i, .sl σ) ∧
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.l σ)), f e = ∑ j', f (i, .lu σ j') ∧
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.u j)), f e = ∑ σ', f (i, .lu σ' j) ∧
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.u j)), f e = f (i, .uv j) := by
  have hA : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.l σ)) = {(i, ME.sl σ)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd]
  have hB : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.l σ)) =
      univ.image (fun j' => (i, ME.lu σ j')) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  have hC : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.u j)) =
      univ.image (fun σ' => (i, ME.lu σ' j)) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  have hD : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.u j)) = {(i, ME.uv j)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, sum_singleton]
  · rw [hB, sum_image]
    all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)
  · rw [hC, sum_image]
    all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)
  · rw [hD, sum_singleton]

end Withholding.Skel

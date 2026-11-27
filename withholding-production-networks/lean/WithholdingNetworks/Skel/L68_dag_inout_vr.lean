import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L68: `dag_inout_vr`

Group: dag. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Edges into and out of the vertices `v_j` and `r_τ` of module `i`.

**Proof hint.** As `dag_inout_lu`. -/
theorem dag_inout_vr {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (j : Fin m) (τ : Fin R) :
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.v j)), f e = f (i, .uv j) ∧
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.v j)), f e = ∑ τ', f (i, .vr j τ') ∧
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.r τ)), f e = ∑ j', f (i, .vr j' τ) ∧
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.r τ)), f e = f (i, .rs τ) := by
  have hA : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.v j)) = {(i, ME.uv j)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  have hB : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.v j)) =
      univ.image (fun τ' => (i, ME.vr j τ')) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  have hC : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.r τ)) =
      univ.image (fun j' => (i, ME.vr j' τ)) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  have hD : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.r τ)) = {(i, ME.rs τ)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, sum_singleton]
  · rw [hB, sum_image]
    all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)
  · rw [hC, sum_image]
    all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)
  · rw [hD, sum_singleton]

end Withholding.Skel

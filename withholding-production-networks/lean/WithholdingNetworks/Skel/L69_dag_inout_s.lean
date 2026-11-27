import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L69: `dag_inout_s`

Group: dag. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Edges at the terminals: `s_i` (`i < k`) has out-edges `s_i l_σ` of module `i`; `s_{i+1}` has in-edges `r_τ s_{i+1}` of module `i`; the source has no in-edge.

**Proof hint.** As `dag_inout_lu`; `Fin.castSucc_inj`, `Fin.succ_inj`, `Fin.succ_ne_zero`, and `i.castSucc ≠ i'.succ` unless `i = i' + 1`. -/
theorem dag_inout_s {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) :
    ∑ e ∈ univ.filter (fun e => dtl e = (Sum.inl i.castSucc : DV k m R)), f e = ∑ σ, f (i, .sl σ) ∧
    ∑ e ∈ univ.filter (fun e => dhd e = (Sum.inl i.succ : DV k m R)), f e = ∑ τ, f (i, .rs τ) ∧
    ∑ e ∈ univ.filter (fun e => dhd e = (Sum.inl 0 : DV k m R)), f e = 0 := by
  have hA : univ.filter (fun e : DE k m R => dtl e = (Sum.inl i.castSucc : DV k m R)) =
      univ.image (fun σ => (i, ME.sl σ)) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm, Fin.castSucc_inj]
  have hB : univ.filter (fun e : DE k m R => dhd e = (Sum.inl i.succ : DV k m R)) =
      univ.image (fun τ => (i, ME.rs τ)) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm, Fin.succ_inj]
  have hC : univ.filter (fun e : DE k m R => dhd e = (Sum.inl 0 : DV k m R)) = ∅ := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, sum_image]
    all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)
  · rw [hB, sum_image]
    all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)
  · rw [hC, sum_empty]

end Withholding.Skel

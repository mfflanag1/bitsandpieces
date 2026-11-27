import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L65: `dag_acyclic`

Group: dag. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The network is acyclic: a rank function increases along every edge.

**Proof hint.** `rank (inl i) = 5 i`, `rank (inr (i, l _)) = 5i+1`, `u ↦ 5i+2`, `v ↦ 5i+3`, `r ↦ 5i+4`; check the five edge kinds (`Fin.val_succ`, `Fin.coe_castSucc`, `omega`). -/
theorem dag_acyclic {k m R : ℕ} : ∃ rank : DV k m R → ℕ, ∀ e, rank (dtl e) < rank (dhd e) := by
  refine ⟨fun v => match v with
    | .inl i => 5 * (i : ℕ)
    | .inr (i, .l _) => 5 * (i : ℕ) + 1
    | .inr (i, .u _) => 5 * (i : ℕ) + 2
    | .inr (i, .v _) => 5 * (i : ℕ) + 3
    | .inr (i, .r _) => 5 * (i : ℕ) + 4, ?_⟩
  intro e
  rcases e with ⟨i, _ | _ | _ | _ | _⟩ <;> simp [dtl, dhd, Fin.val_succ, Fin.coe_castSucc] <;> omega

end Withholding.Skel

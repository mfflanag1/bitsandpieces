import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L72_propFlow_flow
import WithholdingNetworks.Skel.L66_maxFlow_spec

/-!
# Lemma L73: `dag_coalition`

Group: dag. Difficulty guess: easy. Uses: `propFlow_flow` (L72_propFlow_flow), `maxFlow_spec` (L66_maxFlow_spec).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- A coalition holding one left fan, the branches of `J i` and one right fan of every module has worth `≥ min_i Σ_{j∈J i} γ_{ij}` (paper l. 2054–2058).

**Proof hint.** `propFlow_flow` and the first part of `maxFlow_spec`. -/
theorem dag_coalition {k m R : ℕ} (hk : 0 < k) (b : DE k m R → ℝ) (hb : ∀ e, 0 ≤ b e)
    (σ τ : Fin k → Fin R) (J : Fin k → Finset (Fin m)) (S : Finset (DE k m R))
    (hS : ∀ i, (i, ME.sl (σ i)) ∈ S ∧ (i, ME.rs (τ i)) ∈ S ∧
      ∀ j ∈ J i, (i, ME.lu (σ i) j) ∈ S ∧ (i, ME.uv j) ∈ S ∧ (i, ME.vr j (τ i)) ∈ S)
    (V : ℝ) (hV0 : 0 ≤ V) (hV : ∀ i, V ≤ ∑ j ∈ J i, b (i, .uv j))
    (haux : ∀ i, V ≤ b (i, .sl (σ i)) ∧ V ≤ b (i, .rs (τ i)) ∧
      ∀ j ∈ J i, b (i, .uv j) ≤ b (i, .lu (σ i) j) ∧ b (i, .uv j) ≤ b (i, .vr j (τ i))) :
    V ≤ dagWorth b S := by
  obtain ⟨hF, hval⟩ := propFlow_flow hk b hb σ τ J S hS V hV0 hV haux
  calc V = flowVal dtl dhd dsrc (propFlow b σ τ J V) := hval.symm
    _ ≤ dagWorth b S := (maxFlow_spec dtl dhd dsrc dsnk b hb S).1 _ hF

end Withholding.Skel

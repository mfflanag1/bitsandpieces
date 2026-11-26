import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.TriangleQ1
import TreeCycle.TriangleQ2
import TreeCycle.TriangleQ3
import TreeCycle.SubsidyL1
import TreeCycle.SubsidyL2
import TreeCycle.SubsidyL3

/-!
# Pilot: sanity checks of the general definitions (fully proved, not for the swarm)

The general definitions of `DefsTriangle` and `DefsSubsidy` agree with the hand-checked
`q = 1, 2, 3` and `ℓ = 1, 2, 3` files (which were generated from the paper's tables).
For the triangle the labels are matched by `toFin`: `L_0 ↦ 0`, `O_s ↦ 3s-2`,
`L_s ↦ 3s-1`, `R_s ↦ 3s`, the numbering of `TriangleQ1–3`.
-/

namespace TriMarket.Pilot.Sanity

open Finset TriMarket TriMarket.Pilot

/-- The label numbering of `TriangleQ1–3`. -/
def toFin (q : ℕ) : Lab q → Fin (3 * q + 1)
  | Lab.L s => if s.val = 0 then ⟨0, by omega⟩ else ⟨3 * s.val - 1, by omega⟩
  | Lab.O k => ⟨3 * k.val + 1, by omega⟩
  | Lab.R k => ⟨3 * k.val + 3, by omega⟩

theorem toFin_bij1 : Function.Bijective (toFin 1) := by decide +kernel
theorem toFin_bij2 : Function.Bijective (toFin 2) := by decide +kernel
theorem toFin_bij3 : Function.Bijective (toFin 3) := by decide +kernel

theorem q1_matrices : ∀ t u : Lab 1, (Mq 1).A t u = TriangleQ1.M.A (toFin 1 t) (toFin 1 u) ∧
    (Mq 1).B t u = TriangleQ1.M.B (toFin 1 t) (toFin 1 u) ∧
    (Mq 1).C t u = TriangleQ1.M.C (toFin 1 t) (toFin 1 u) := by decide +kernel
theorem q2_matrices : ∀ t u : Lab 2, (Mq 2).A t u = TriangleQ2.M.A (toFin 2 t) (toFin 2 u) ∧
    (Mq 2).B t u = TriangleQ2.M.B (toFin 2 t) (toFin 2 u) ∧
    (Mq 2).C t u = TriangleQ2.M.C (toFin 2 t) (toFin 2 u) := by decide +kernel
theorem q3_matrices : ∀ t u : Lab 3, (Mq 3).A t u = TriangleQ3.M.A (toFin 3 t) (toFin 3 u) ∧
    (Mq 3).B t u = TriangleQ3.M.B (toFin 3 t) (toFin 3 u) ∧
    (Mq 3).C t u = TriangleQ3.M.C (toFin 3 t) (toFin 3 u) := by decide +kernel

theorem q1_vectors : ∀ i : Player (Lab 1), phi 1 i = TriangleQ1.phi (i.1, toFin 1 i.2) ∧
    psi 1 i = TriangleQ1.psi (i.1, toFin 1 i.2) ∧ H 1 i = TriangleQ1.H (i.1, toFin 1 i.2) ∧
    pstar 1 i = TriangleQ1.pstar (i.1, toFin 1 i.2) := by decide +kernel
theorem q2_vectors : ∀ i : Player (Lab 2), phi 2 i = TriangleQ2.phi (i.1, toFin 2 i.2) ∧
    psi 2 i = TriangleQ2.psi (i.1, toFin 2 i.2) ∧ H 2 i = TriangleQ2.H (i.1, toFin 2 i.2) ∧
    pstar 2 i = TriangleQ2.pstar (i.1, toFin 2 i.2) := by decide +kernel
theorem q3_vectors : ∀ i : Player (Lab 3), phi 3 i = TriangleQ3.phi (i.1, toFin 3 i.2) ∧
    psi 3 i = TriangleQ3.psi (i.1, toFin 3 i.2) ∧ H 3 i = TriangleQ3.H (i.1, toFin 3 i.2) ∧
    pstar 3 i = TriangleQ3.pstar (i.1, toFin 3 i.2) := by decide +kernel

theorem l1_market : (∀ i j : Fin 3, subA 1 i j = SubsidyL1.M.A i j ∧ subB 1 i j = SubsidyL1.M.B i j ∧
    subC 1 i j = SubsidyL1.M.C i j) ∧ Psp 1 = SubsidyL1.Psp ∧ ∀ i, ystar 1 i = SubsidyL1.ystar i := by
  decide +kernel
theorem l2_market : (∀ i j : Fin 5, subA 2 i j = SubsidyL2.M.A i j ∧ subB 2 i j = SubsidyL2.M.B i j ∧
    subC 2 i j = SubsidyL2.M.C i j) ∧ Psp 2 = SubsidyL2.Psp ∧ ∀ i, ystar 2 i = SubsidyL2.ystar i := by
  decide +kernel
theorem l3_market : (∀ i j : Fin 7, subA 3 i j = SubsidyL3.M.A i j ∧ subB 3 i j = SubsidyL3.M.B i j ∧
    subC 3 i j = SubsidyL3.M.C i j) ∧ Psp 3 = SubsidyL3.Psp ∧ ∀ i, ystar 3 i = SubsidyL3.ystar i := by
  decide +kernel


/-! Small-case checks of pilot lemma statements (evidence that they are true as stated). -/

theorem phi_psi_params_small : (∀ i, phi 1 i = alloc 1 (phiParams 1) i) ∧
    (∀ i, phi 2 i = alloc 2 (phiParams 2) i) ∧ (∀ i, phi 3 i = alloc 3 (phiParams 3) i) ∧
    (∀ i, psi 3 i = alloc 3 psiParams i) := by decide +kernel

theorem feasible_small : (phiParams 3).Feasible 3 ∧ psiParams.Feasible 3 ∧
    (pstarParams 3).Feasible 3 ∧ (pstarParams 1).Feasible 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold Params.Feasible; decide +kernel)

theorem sub_worth_small : (∀ t, t ∉ Psp 3 → (Msub 3).worth t ≤ 3) ∧
    (∀ t, t ∉ Psp 2 → (Msub 2).worth t ≤ 3) ∧ ∀ s, (Msub 3).worth (spec 3 s) = 5 := by
  decide +kernel

theorem thrCol_good_small : ∀ c : Fin 4, ∀ r : Fin 7, FreeLabel 3 c r → ∀ a₀ : Fin 3,
    GoodColouring 3 (fun j => if j = r then a₀ else thrCol 3 c j) := by
  unfold FreeLabel GoodColouring; decide +kernel

end TriMarket.Pilot.Sanity

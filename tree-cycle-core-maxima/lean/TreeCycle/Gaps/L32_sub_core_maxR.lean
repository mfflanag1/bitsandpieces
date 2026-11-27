import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L22_diag_tightR

/-! # Lemma L32: `sub_core_maxR` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `eq:familyvalues` over `ℝ`: every real core maximum of `M^ℓ` equals 3.

**Proof hint.** Attainment: `(sub_core_max ℓ i).1` (rational witness) and `coreR_of_core`; `castR`, `push_cast`. Bound: `diag_tightR` at label `i.2` (with `hT` from `sub_T_eq` and the diagonal worths `1+1+1`, as in the proof of `sub_core_max`, L36), nonnegativity of the other two players (`mem_coreR_iff`). -/
theorem sub_core_maxR (ℓ : ℕ) (i : Player (Fin (2 * ℓ + 1))) :
    IsCoreMaxIn (Msub ℓ).coreR i 3 := by
  have hdiag : ∀ j : Fin (2 * ℓ + 1), (Msub ℓ).worth (j, j, j) = 3 := by
    intro j
    simp [Market.worth, Msub, subA, subB, subC]
    norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨p, hp, hpi⟩, -⟩ := sub_core_max ℓ i
    refine ⟨castR p, coreR_of_core _ hp, ?_⟩
    simp [castR, hpi]
  · intro p hp
    obtain ⟨a, j⟩ := i
    have hT : (Msub ℓ).v univ = ∑ j, (Msub ℓ).worth (j, j, j) := by
      rw [sub_T_eq]
      simp [hdiag]
      ring
    have hd := diag_tightR (Msub ℓ) hT hp j
    simp only [hdiag] at hd
    have hnn := ((mem_coreR_iff _ p).mp hp).1
    have hsum : p (0, j) + p (1, j) + p (2, j) = 3 := by
      simp only [payR] at hd
      norm_num at hd
      linarith
    have h0 := hnn (0, j)
    have h1 := hnn (1, j)
    have h2 := hnn (2, j)
    fin_cases a <;> simp <;> linarith

end TriMarket.Gaps

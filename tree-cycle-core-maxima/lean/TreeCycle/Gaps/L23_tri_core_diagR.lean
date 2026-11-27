import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L22_diag_tightR

/-!
# Gaps lemma L23: `tri_core_diagR`

Group: realtri. Difficulty guess: easy. Uses: `diag_tightR` (L22_diag_tightR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L23_tri_core_diagR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Tightness of the diagonal teams of `M_q` over `ℝ` (real copy of `tri_core_diag`, `eq:diagonal-triangle`).

**Proof hint.** Copy the proof of `tri_core_diag` (L13): `hT` from `tri_alloc_mem_core` and `tri_diag`; `diag_tightR`; `simp [payR, Market.worth, Mq, triA, triB, triC]`; `linarith`. -/
theorem tri_core_diagR {q : ℕ} {p : Player (Lab q) → ℝ} (hp : p ∈ (Mq q).coreR) :
    (∀ s, p (0, Lab.L s) + p (1, Lab.L s) + p (2, Lab.L s) = 1) ∧
      (∀ k, p (0, Lab.R k) + p (1, Lab.R k) + p (2, Lab.R k) = 1) ∧
        ∀ k, p (0, Lab.O k) + p (1, Lab.O k) + p (2, Lab.O k) = 4 := by
  have hT : (Mq q).v univ = ∑ j, (Mq q).worth (j, j, j) :=
    (tri_alloc_mem_core q).1.trans (tri_diag q).2.symm
  refine ⟨fun s => ?_, fun k => ?_, fun k => ?_⟩
  · have h := diag_tightR (Mq q) hT hp (Lab.L s)
    simp [payR, Market.worth, Mq, triA, triB, triC] at h
    linarith
  · have h := diag_tightR (Mq q) hT hp (Lab.R k)
    simp [payR, Market.worth, Mq, triA, triB, triC] at h
    linarith
  · have h := diag_tightR (Mq q) hT hp (Lab.O k)
    simp [payR, Market.worth, Mq, triA, triB, triC] at h
    linarith

end TriMarket.Gaps

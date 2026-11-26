import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L02_diag_tight
import TreeCycle.Pilot.L08_tri_diag
import TreeCycle.Pilot.L09_tri_alloc_mem_core

/-!
# Pilot lemma L13: `tri_core_diag`

Group: triangle. Difficulty guess: easy. Uses: `diag_tight` (L02_diag_tight), `tri_diag` (L08_tri_diag), `tri_alloc_mem_core` (L09_tri_alloc_mem_core).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L13_tri_core_diag.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Tightness of the diagonal teams in `M_q` (Lemma `lem:core`, used for `eq:diagonal-triangle`).

**Proof hint.** `diag_tight (Mq q) hT hp t` with `hT : (Mq q).v univ = ∑ t, worth (t,t,t)` from
`tri_alloc_mem_core` and `tri_diag`. Then compute the diagonal worths (`simp [pay, Market.worth,
Mq, triA, triB, triC]`). -/
theorem tri_core_diag {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) :
    (∀ s, p (0, Lab.L s) + p (1, Lab.L s) + p (2, Lab.L s) = 1) ∧
      (∀ k, p (0, Lab.R k) + p (1, Lab.R k) + p (2, Lab.R k) = 1) ∧
        ∀ k, p (0, Lab.O k) + p (1, Lab.O k) + p (2, Lab.O k) = 4 := by
  have hT : (Mq q).v univ = ∑ j, (Mq q).worth (j, j, j) :=
    (tri_alloc_mem_core q).1.trans (tri_diag q).2.symm
  refine ⟨fun s => ?_, fun k => ?_, fun k => ?_⟩
  · have h := diag_tight (Mq q) hT hp (Lab.L s)
    simp [pay, Market.worth, Mq, triA, triB, triC] at h
    linarith
  · have h := diag_tight (Mq q) hT hp (Lab.R k)
    simp [pay, Market.worth, Mq, triA, triB, triC] at h
    linarith
  · have h := diag_tight (Mq q) hT hp (Lab.O k)
    simp [pay, Market.worth, Mq, triA, triB, triC] at h
    linarith

end TriMarket.Pilot

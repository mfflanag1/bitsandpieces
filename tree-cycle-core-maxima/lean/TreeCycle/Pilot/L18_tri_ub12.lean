import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L13_tri_core_diag
import TreeCycle.Pilot.L15_tri_step

/-!
# Pilot lemma L18: `tri_ub12`

Group: triangle. Difficulty guess: medium. Uses: `tri_core_diag` (L13_tri_core_diag), `tri_step` (L15_tri_step).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L18_tri_ub12.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`, 'Upper bounds', sectors 2 and 3: every coordinate is at most one.

**Proof hint.** Nonnegativity: `((mem_core_iff _ p).mp hp).1.1`. `L s`, `R k`: the diagonal team has worth 1
(`tri_core_diag`), so `p(1,·), p(2,·) ≤ 1`. `O k`: by `tri_step`,
`p(1,O k) + p(2,O k) ≤ l_(k+1) = p(2, L k.succ) ≤ 1`, and both are ≥ 0. -/
theorem tri_ub12 {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) (t : Lab q) :
    p (1, t) ≤ 1 ∧ p (2, t) ≤ 1 := by
  have hnn := ((mem_core_iff _ p).mp hp).1.1
  obtain ⟨hL, hR, -⟩ := tri_core_diag hp
  rcases t with s | k | k
  · have h := hL s
    constructor <;> linarith [hnn (0, Lab.L s), hnn (1, Lab.L s), hnn (2, Lab.L s)]
  · have hs := (tri_step hp k).2
    have h := hL k.succ
    constructor <;> linarith [hnn (0, Lab.L k.succ), hnn (1, Lab.L k.succ), hnn (2, Lab.L k.succ),
      hnn (0, Lab.L 0), hnn (2, Lab.R k), hnn (1, Lab.O k), hnn (2, Lab.O k)]
  · have h := hR k
    constructor <;> linarith [hnn (0, Lab.R k), hnn (1, Lab.R k), hnn (2, Lab.R k)]

end TriMarket.Pilot

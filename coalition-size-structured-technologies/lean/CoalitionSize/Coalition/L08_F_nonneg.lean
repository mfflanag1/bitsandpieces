import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L06_le_F

/-!
# Coalition skeleton lemma L08: `F_nonneg`

Group: geom. Difficulty guess: easy. Uses: le_F.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L08_F_nonneg.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `F c ≥ 0` for `c ≥ 0` (the zero packing).

**Proof hint.** `le_F` with `x = 0`: `Feasible c 0` since `load 0 r = 0 ≤ c r` (`simp [load]`); `Σ 0 = 0`. -/
theorem F_nonneg {c : Fin 7 → ℝ} (hc : ∀ r, 0 ≤ c r) : 0 ≤ F c := by
  have h : ∑ l, (0 : Fin 7 → ℝ) l ≤ F c :=
    le_F (c := c) (x := 0) ⟨fun l => le_refl _, fun r => by simp [load, hc r]⟩
  simpa using h

end Coalition

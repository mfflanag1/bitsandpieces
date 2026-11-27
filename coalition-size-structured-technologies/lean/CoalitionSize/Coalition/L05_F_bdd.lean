import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L04_load_sum

/-!
# Coalition skeleton lemma L05: `F_bdd`

Group: geom. Difficulty guess: easy. Uses: load_sum.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L05_F_bdd.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The set of packing values is bounded above (by `(Σ_r c_r)/3`).

**Proof hint.** `refine ⟨(∑ r, c r) / 3, ?_⟩`; `rintro _ ⟨x, hx, rfl⟩`; from `load_sum x` and `Finset.sum_le_sum (fun r _ => hx.2 r)` get `3 * Σ x ≤ Σ c`; `linarith`. -/
theorem F_bdd (c : Fin 7 → ℝ) :
    BddAbove ((fun x : Fin 7 → ℝ => ∑ l, x l) '' {x | Feasible c x}) := by
  refine ⟨(∑ r, c r) / 3, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ∑ r, load x r ≤ ∑ r, c r := Finset.sum_le_sum (fun r _ => hx.2 r)
  have h2 := load_sum x
  simp only
  linarith

end Coalition

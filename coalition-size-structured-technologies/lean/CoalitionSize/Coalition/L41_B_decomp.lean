import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton lemma L41: `B_decomp`

Group: asym. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L41_B_decomp.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Algebraic form of `B_s/√s` used for the limit.

**Proof hint.** `push_cast [B]`; with `h = (s+1)/2 ≥ 1` and `s ≥ 1`, rewrite `√(s/h) = √s/√h` (`Real.sqrt_div'`), `√s * √s = s` (`Real.mul_self_sqrt`), then `field_simp` and `ring`. -/
theorem B_decomp (s : ℕ) (hs : 1 ≤ s) :
    (B s : ℝ) / Real.sqrt s = 1 / Real.sqrt s + 2 / 3 * (((s : ℝ) - 1) / s) *
      Real.sqrt ((s : ℝ) / (((s + 1) / 2 : ℕ) : ℝ)) *
      ((Q ((s + 1) / 2) : ℝ) / Real.sqrt (((s + 1) / 2 : ℕ) : ℝ)) * (((s : ℝ) - 1) / s) ^ (s - (s + 1) / 2) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh0 : (((s + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqs : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hs)).ne'
  have hsqh : Real.sqrt (((s + 1) / 2 : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < (s + 1) / 2))).ne'
  have hsq : Real.sqrt ((s : ℝ) / (((s + 1) / 2 : ℕ) : ℝ)) =
      Real.sqrt (s : ℝ) / Real.sqrt (((s + 1) / 2 : ℕ) : ℝ) :=
    Real.sqrt_div (Nat.cast_nonneg s) _
  rw [hsq]
  unfold B
  push_cast
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg ((s + 1) / 2)), Real.sq_sqrt (Nat.cast_nonneg s)]
  ring

end Coalition

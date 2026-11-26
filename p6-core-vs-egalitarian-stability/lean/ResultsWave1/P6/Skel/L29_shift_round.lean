import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L28_shift_step

/-!
# Skeleton lemma L29: `shift_round`

Group: shift. Difficulty guess: easy. Uses: `shift_step` (L28_shift_step).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L29_shift_round.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Section 5, opening: every round of `w + (α,…,α)` is the corresponding round of `w` shifted by `α`.

**Proof hint.** `intro k; induction k with`: zero: `round _ 0 = init`, `P = ∅`, so `⟨rfl, by simp [init]⟩`. succ: `simp only [round]; exact (shift_step g α ih).2`. -/
theorem shift_round {n : ℕ} (g : Finset (Fin n) → ℝ) (α : ℝ) :
    ∀ k, ShiftRel α (round g k) (round (translate g (fun _ => α)) k) := by
  intro k
  induction k with
  | zero =>
    show ShiftRel α (init : State n ℝ) init
    simp [ShiftRel, init]
  | succ k ih =>
    show ShiftRel α (step g (round g k)) (step (translate g (fun _ => α)) (round (translate g (fun _ => α)) k))
    exact (shift_step g α ih).2

end P6.Skel

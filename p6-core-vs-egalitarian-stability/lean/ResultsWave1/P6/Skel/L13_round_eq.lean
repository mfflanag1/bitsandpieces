import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L12_step_eq

/-!
# Skeleton lemma L13: `round_eq`

Group: ray. Difficulty guess: easy. Uses: `step_eq` (L12_step_eq).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L13_round_eq.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- On a certified piece, the real procedure for `v_t` follows the symbolic trace: `round (vt t) j` is the evaluated state after round `j`.

**Proof hint.** Unpack `hp` (`simp only [roundsOK, Bool.and_eq_true, decide_eq_true_eq] at hp`) to get `hr : ∀ j < p.certs.length, roundOK p.I (before p.sts j) (before p.sts (j+1)) (p.certs.getD j ⟨[], []⟩) = true`. `intro j hj; induction j with`: zero: `round _ 0 = init`; `simp [round, init, before, aInit, evalSt, Aff.eval]` (both are `⟨∅, fun _ => 0⟩`). succ: `rw [round, ih (by omega)]` then `exact step_eq (hr j (by omega)) ht`. -/
theorem round_eq {p : Piece} {t : ℝ} (hp : roundsOK p = true) (ht : p.I.Mem t) :
    ∀ j ≤ p.certs.length, round (vt t) j = evalSt (before p.sts j) t := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [round, init, before, aInit, evalSt, Aff.eval]
  | succ j ih =>
    intro hj
    simp only [roundsOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨_, hr⟩ := hp
    rw [round, ih (by omega)]
    exact step_eq (hr j (by omega)) ht

end P6.Skel

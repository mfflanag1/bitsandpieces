import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L31: `ss_relabel`

Group: lemma. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L31_ss_relabel.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- l. 295–297: in the player order `(5,2,4,6,1,3)` the vectors `U`, `V` read `(2,1,1,0,0,0)`, `(0,0,0,2,1,1)`, so `w` is the game `min(ssA(S), ssB(S))` after relabelling (the identification with Shellshear–Sudhölter's Example 4.3 itself is cited).

**Proof hint.** `decide +kernel` (all three parts are finite checks over `Fin 6` and `Finset (Fin 6)`). -/
theorem ss_relabel : Function.Bijective ssOrder ∧
    (∀ j, Uq (ssOrder j) = ssA j ∧ Vq (ssOrder j) = ssB j) ∧
    ∀ S : Finset (Fin 6), wq (S.image ssOrder) = min (∑ j ∈ S, ssA j) (∑ j ∈ S, ssB j) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end P6.Skel

import ResultsWave1.P6.Skel.Defs

/-! # Lemma L31: `ss_relabel` -/

namespace P6.Skel

open Finset P6

/-- l. 295–297: in the player order `(5,2,4,6,1,3)` the vectors `U`, `V` read `(2,1,1,0,0,0)`, `(0,0,0,2,1,1)`, so `w` is the game `min(ssA(S), ssB(S))` after relabelling (the identification with Shellshear–Sudhölter's Example 4.3 itself is cited).

**Proof hint.** `decide +kernel` (all three parts are finite checks over `Fin 6` and `Finset (Fin 6)`). -/
theorem ss_relabel : Function.Bijective ssOrder ∧
    (∀ j, Uq (ssOrder j) = ssA j ∧ Vq (ssOrder j) = ssB j) ∧
    ∀ S : Finset (Fin 6), wq (S.image ssOrder) = min (∑ j ∈ S, ssA j) (∑ j ∈ S, ssB j) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end P6.Skel

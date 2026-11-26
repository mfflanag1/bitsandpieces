import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L28_shift_step
import ResultsWave1.P6.Skel.L29_shift_round

/-!
# Skeleton lemma L30: `shift_stable`

Group: shift. Difficulty guess: medium. Uses: `shift_step` (L28_shift_step), `shift_round` (L29_shift_round).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L30_shift_stable.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Section 5, opening (l. 456–461): `w + (α,…,α)` is egalitarian stable iff `w` is; same terminal round, claims shifted by `α`.

**Proof hint.** Let `g' = translate g (fun _ => α)`. `(round g' k).P = (round g k).P` by `(shift_round g α k).1`, so `IsTerminal g' k ↔ IsTerminal g k` (`simp [IsTerminal, this]`). `admColl g' k = admColl g k` by `(shift_step g α (shift_round g α (k-1))).1` (`unfold admColl`). Hence the stability equivalence. Claims: for terminal `k`, every `i ∈ univ = (round g k).P`, so `(shift_round g α k).2 i` gives the shift. -/
theorem shift_stable {n : ℕ} (g : Finset (Fin n) → ℝ) (α : ℝ) :
    (EgalitarianStable (translate g (fun _ => α)) ↔ EgalitarianStable g) ∧
      ∀ k, IsTerminal g k → IsTerminal (translate g (fun _ => α)) k ∧
        ∀ i, claims (translate g (fun _ => α)) k i = claims g k i + α := by
  have hR : ∀ k, (round (translate g (fun _ => α)) k).P = (round g k).P ∧
      ∀ i ∈ (round g k).P, (round (translate g (fun _ => α)) k).γ i = (round g k).γ i + α := by
    intro k
    have h := shift_round g α k
    unfold ShiftRel at h
    exact h
  have hPeq : ∀ k, (round (translate g (fun _ => α)) k).P = (round g k).P := fun k => (hR k).1
  have hA : ∀ k, admColl (translate g (fun _ => α)) k = admColl g k := by
    intro k
    unfold admColl
    exact (shift_step g α (shift_round g α (k - 1))).1
  refine ⟨?_, ?_⟩
  · unfold EgalitarianStable
    simp only [IsTerminal, hPeq, hA]
  · intro k hk
    have hk' := hk
    unfold IsTerminal at hk'
    refine ⟨?_, ?_⟩
    · unfold IsTerminal
      simp only [hPeq]
      exact hk'
    · intro i
      unfold claims
      have hi : i ∈ (round g k).P := by
        rw [hk'.2.1]
        exact Finset.mem_univ i
      exact (hR k).2 i hi

end P6.Skel

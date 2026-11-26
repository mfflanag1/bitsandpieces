import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L27_shift_chi_mx

/-!
# Skeleton lemma L28: `shift_step`

Group: shift. Difficulty guess: medium. Uses: `shift_chi_mx` (L27_shift_chi_mx).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L28_shift_step.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Section 5, opening: the admissible collections of `w` and `w + (α,…,α)` coincide, and one round preserves the shift relation.

**Proof hint.** (adm) `unfold adm; ext S; simp only [Finset.mem_filter]`; for nonempty `S`: `∑_{i∈S} (χ_i + α) = ∑ χ_i + S.card * α` and `translate g _ S = g S + S.card * α`, so the sum conditions are equivalent (`add_right_cancel`); `χ_i + α = m_i + α ↔ χ_i = m_i` by (`shift_chi_mx`). (step) `ShiftRel`: `P` equal by (adm) and `h.1`; for `i` in the new `P`: if `i ∉ st.P` both sides are maxima, use `(shift_chi_mx ..).2 i`; if `i ∈ st.P` use `h.2 i`. Unfold `step`; the `if` conditions agree after rewriting `h.1` and (adm). -/
theorem shift_step {n : ℕ} (g : Finset (Fin n) → ℝ) (α : ℝ) {st st' : State n ℝ}
    (h : ShiftRel α st st') :
    adm (translate g (fun _ => α)) st' = adm g st ∧
      ShiftRel α (step g st) (step (translate g (fun _ => α)) st') := by
  have hm := (shift_chi_mx g α h).2
  have htr : ∀ S : Finset (Fin n), translate g (fun _ => α) S = g S + S.card * α := by
    intro S; simp [translate, xs, Finset.sum_const, nsmul_eq_mul]
  have hsumS : ∀ S : Finset (Fin n), ∑ i ∈ S, chi (translate g (fun _ => α)) st' S i
      = ∑ i ∈ S, chi g st S i + S.card * α := by
    intro S
    rw [Finset.sum_congr rfl (fun i hi => (shift_chi_mx g α h).1 S i hi), Finset.sum_add_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hadm : adm (translate g (fun _ => α)) st' = adm g st := by
    unfold adm
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hsum, hmx⟩
      refine ⟨hne, ?_, ?_⟩
      · have := hsum
        rw [hsumS S, htr S] at this
        linarith
      · intro i hi
        have := hmx i hi
        rw [(shift_chi_mx g α h).1 S i hi, (shift_chi_mx g α h).2 i] at this
        linarith
    · rintro ⟨hne, hsum, hmx⟩
      refine ⟨hne, ?_, ?_⟩
      · rw [hsumS S, htr S]
        linarith
      · intro i hi
        rw [(shift_chi_mx g α h).1 S i hi, (shift_chi_mx g α h).2 i]
        linarith [hmx i hi]
  obtain ⟨hP, hγ⟩ := h
  refine ⟨hadm, ?_⟩
  unfold ShiftRel step
  simp only [hadm, hP]
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases hn : i ∈ st.P
  · simp [hn, hγ i hn]
  · simp [hn, hi, hm i]

end P6.Skel

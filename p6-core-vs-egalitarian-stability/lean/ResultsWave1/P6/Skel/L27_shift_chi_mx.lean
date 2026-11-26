import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L27: `shift_chi_mx`

Group: shift. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L27_shift_chi_mx.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- Section 5, opening (l. 459–460): for the constant translate `w + (α,…,α)`, every `χ_i(S)` (`i ∈ S`) and every `m_i` shifts by `α`.

**Proof hint.** `obtain ⟨hP, hγ⟩ := h`. (χ) `unfold chi; rw [hP]; split_ifs with hi`: fixed `i`: `hγ i hi`. Otherwise `translate g (fun _ => α) S = g S + S.card * α` (`simp [translate, xs, Finset.sum_const, nsmul_eq_mul]`), `∑ j ∈ S ∩ P, (γ j + α) = ∑ γ j + (S ∩ P).card * α` (`Finset.sum_congr` with `hγ`, `Finset.sum_add_distrib`), and `S.card = (S ∩ P).card + (S \ P).card` (`Finset.card_inter_add_card_sdiff`); `(S \ P).card ≠ 0` since `i ∈ S \ P`; `field_simp; ring`. (m) `unfold mx`; `le_antisymm` with `Finset.sup'_le`/`Finset.le_sup'` on both sides, using (χ) for `T` in the filter `i ∈ T` (or `Finset.sup'_comp_eq...`/`Finset.sup'_add` style lemmas). -/
theorem shift_chi_mx {n : ℕ} (g : Finset (Fin n) → ℝ) (α : ℝ) {st st' : State n ℝ}
    (h : ShiftRel α st st') :
    (∀ S i, i ∈ S → chi (translate g (fun _ => α)) st' S i = chi g st S i + α) ∧
      ∀ i, mx (translate g (fun _ => α)) st' i = mx g st i + α := by
  obtain ⟨hP, hγ⟩ := h
  have htr : ∀ S : Finset (Fin n), translate g (fun _ => α) S = g S + S.card * α := by
    intro S; simp [translate, xs, Finset.sum_const, nsmul_eq_mul]
  have h1 : ∀ S i, i ∈ S → chi (translate g (fun _ => α)) st' S i = chi g st S i + α := by
    intro S i hi
    by_cases hiP : i ∈ st.P
    · simp only [chi, hP, hiP, ↓reduceIte]
      exact hγ i hiP
    · have hc : ((S \ st.P).card : ℝ) ≠ 0 := by
        have hmem : i ∈ S \ st.P := Finset.mem_sdiff.2 ⟨hi, hiP⟩
        exact_mod_cast (Finset.card_pos.2 ⟨i, hmem⟩).ne'
      have hsum : ∑ j ∈ S ∩ st.P, st'.γ j = ∑ j ∈ S ∩ st.P, st.γ j + ((S ∩ st.P).card : ℝ) * α := by
        rw [Finset.sum_congr rfl (fun j hj => hγ j (Finset.mem_inter.1 hj).2), Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul]
      have hc' : (S ∩ st.P).card + (S \ st.P).card = S.card := Finset.card_inter_add_card_sdiff S st.P
      have hcard : (S.card : ℝ) = ((S ∩ st.P).card : ℝ) + ((S \ st.P).card : ℝ) := by
        rw [← hc']; push_cast; ring
      simp only [chi, hP, hiP, ↓reduceIte, htr, hsum]
      rw [hcard]
      field_simp
      ring
  refine ⟨h1, ?_⟩
  intro i
  apply le_antisymm
  · unfold mx
    apply Finset.sup'_le
    intro T hT
    have hiT : i ∈ T := (Finset.mem_filter.1 hT).2
    rw [h1 T i hiT]
    have hle := Finset.le_sup' (fun T => chi g st T i) hT
    linarith
  · have key : mx g st i ≤ mx (translate g (fun _ => α)) st' i - α := by
      unfold mx
      apply Finset.sup'_le
      intro T hT
      have hiT : i ∈ T := (Finset.mem_filter.1 hT).2
      have hle := Finset.le_sup' (fun T => chi (translate g (fun _ => α)) st' T i) hT
      have e := h1 T i hiT
      linarith
    linarith

end P6.Skel

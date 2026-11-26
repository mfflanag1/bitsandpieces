import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L01_aff_eval
import ResultsWave1.P6.Skel.L04_chi_aff
import ResultsWave1.P6.Skel.L05_nonnegOn_sound

/-!
# Skeleton lemma L08: `mx_of_mwValid`

Group: ray. Difficulty guess: medium. Uses: `aff_eval` (L01_aff_eval), `chi_aff` (L04_chi_aff), `nonnegOn_sound` (L05_nonnegOn_sound).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L08_mx_of_mwValid.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- A valid max witness gives the maximum `m_i = max_{T ∋ i} χ_i(T)` at every `t ∈ I`.

**Proof hint.** From `h` (`simp [mwValid, Bool.and_eq_true, decide_eq_true_eq] at h`) get `hi : i ∈ ofMask m` and `hT : ∀ T, i ∈ T → nonnegOn I (achi st (ofMask m) i - achi st T i) = true`. `unfold mx`; `apply le_antisymm`. (≤) `Finset.sup'_le`: for `T` in the filter, `chi_aff` and `nonnegOn_sound (hT T _) ht` with `(aff_eval ..).2.1` give `Aff.eval (achi st T i) t ≤ Aff.eval (achi st (ofMask m) i) t`. (≥) `Finset.le_sup'` at `T = ofMask m` (member of the filter since `i ∈ ofMask m`), then `chi_aff`. -/
theorem mx_of_mwValid {I : Itv} {st : State 6 Aff} {m : ℕ} {i : Fin 6} {t : ℝ}
    (h : mwValid I st m i = true) (ht : I.Mem t) :
    mx (vt t) (evalSt st t) i = Aff.eval (achi st (ofMask m) i) t := by
  simp only [mwValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, hT⟩ := h
  have hsub : ∀ f g : Aff, Aff.eval (f - g) t = Aff.eval f t - Aff.eval g t := by
    intro f g; simp only [Aff.eval, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub]; ring
  have hle : ∀ T : Finset (Fin 6), i ∈ T →
      Aff.eval (achi st T i) t ≤ Aff.eval (achi st (ofMask m) i) t := by
    intro T hT'
    have h0 := nonnegOn_sound (hT T hT') ht
    rw [hsub] at h0
    linarith
  unfold mx
  simp only [chi_aff]
  apply le_antisymm
  · apply Finset.sup'_le
    intro T hT'
    exact hle T (Finset.mem_filter.mp hT').2
  · exact Finset.le_sup' (fun T => Aff.eval (achi st T i) t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

end P6.Skel

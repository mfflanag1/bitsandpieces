import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L02_aff_eval_sum
import ResultsWave1.P6.Skel.L03_vt_aff
import ResultsWave1.P6.Skel.L04_chi_aff
import ResultsWave1.P6.Skel.L07_eqOn_sound
import ResultsWave1.P6.Skel.L08_mx_of_mwValid

/-!
# Skeleton lemma L09: `mem_adm_of_inOK`

Group: ray. Difficulty guess: medium. Uses: `aff_eval_sum` (L02_aff_eval_sum), `vt_aff` (L03_vt_aff), `chi_aff` (L04_chi_aff), `eqOn_sound` (L07_eqOn_sound), `mx_of_mwValid` (L08_mx_of_mwValid).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L09_mem_adm_of_inOK.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- A coalition declared admissible (`inOK`) is in `A^k` at every `t ∈ I`.

**Proof hint.** `unfold adm; rw [Finset.mem_filter]`; `refine ⟨mem_univ _, hS, ?_, ?_⟩`. Unpack `h` with `simp only [inOK, Bool.and_eq_true, decide_eq_true_eq] at h`. Sum: `∑ i ∈ S, chi .. S i = ∑ i ∈ S, Aff.eval (achi st S i) t` (`Finset.sum_congr` + `chi_aff`) `= Aff.eval (sumChi st S) t` (`aff_eval_sum`, `sumChi`) `= Aff.eval (vAff S) t` (`eqOn_sound h.1 ht`) `= vt t S` (`vt_aff`). Members: for `i ∈ S`, `chi_aff`, then `eqOn_sound (h.2 i hi).2 ht` and `(mx_of_mwValid (h.2 i hi).1 ht).symm`. -/
theorem mem_adm_of_inOK {I : Itv} {st : State 6 Aff} {mw : List ℕ} {S : Finset (Fin 6)}
    {t : ℝ} (h : inOK I st mw S = true) (hS : S.Nonempty) (ht : I.Mem t) :
    S ∈ adm (vt t) (evalSt st t) := by
  simp only [inOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hE, hM⟩ := h
  have hE' := eqOn_sound hE ht
  have hsumE : ∀ (s : Finset (Fin 6)) (γ : Fin 6 → Aff),
      Aff.eval (∑ j ∈ s, γ j) t = ∑ j ∈ s, Aff.eval (γ j) t := by
    intro s γ
    simp only [Aff.eval, Prod.fst_sum, Prod.snd_sum, Rat.cast_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
  simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hS, ?_, ?_⟩
  · rw [vt_aff t S, ← hE']
    simp only [sumChi]
    rw [hsumE]
    exact Finset.sum_congr rfl (fun i _ => chi_aff st t S i)
  · intro i hi
    obtain ⟨hmw, hEq⟩ := hM i hi
    rw [chi_aff, mx_of_mwValid hmw ht]
    exact eqOn_sound hEq ht

end P6.Skel

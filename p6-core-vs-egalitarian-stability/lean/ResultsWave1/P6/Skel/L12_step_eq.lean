import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L11_adm_eq
import ResultsWave1.P6.Skel.L08_mx_of_mwValid
import ResultsWave1.P6.Skel.L07_eqOn_sound

/-!
# Skeleton lemma L12: `step_eq`

Group: ray. Difficulty guess: medium. Uses: `adm_eq` (L11_adm_eq), `mx_of_mwValid` (L08_mx_of_mwValid), `eqOn_sound` (L07_eqOn_sound).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L12_step_eq.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- A certified round computes `step` exactly: the next real state is the evaluation of `st'` on `I`.

**Proof hint.** Unpack `h`: `simp only [roundOK, Bool.and_eq_true, decide_eq_true_eq] at h`, giving `⟨⟨hcls, hP⟩, hγ⟩`. `unfold step`; `rw [adm_eq hcls ht, ← hP]`. The goal is `State.mk st'.P (fun i => if i ∈ st'.P ∧ i ∉ (evalSt st t).P then mx .. i else (evalSt st t).γ i) = evalSt st' t`; `simp only [evalSt]` and `congr 1; funext i`. Note `(evalSt st t).P = st.P` (rfl). `split_ifs with hi`: new player: `mx_of_mwValid ((hγ i).1 hi).1 ht` and `(eqOn_sound ((hγ i).1 hi).2 ht).symm`; otherwise `(eqOn_sound ((hγ i).2 hi) ht).symm`. -/
theorem step_eq {I : Itv} {st st' : State 6 Aff} {c : RoundCert} {t : ℝ}
    (h : roundOK I st st' c = true) (ht : I.Mem t) :
    step (vt t) (evalSt st t) = evalSt st' t := by
  simp only [roundOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcls, hP⟩, hγ⟩ := h
  unfold step
  rw [adm_eq hcls ht, ← hP]
  show State.mk st'.P _ = State.mk st'.P (fun i => Aff.eval (st'.γ i) t)
  congr 1
  funext i
  split_ifs with hi
  · rw [mx_of_mwValid ((hγ i).1 hi).1 ht]
    exact (eqOn_sound ((hγ i).1 hi).2 ht).symm
  · exact (eqOn_sound ((hγ i).2 hi) ht).symm

end P6.Skel

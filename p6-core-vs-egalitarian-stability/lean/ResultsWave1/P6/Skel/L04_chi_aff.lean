import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L01_aff_eval
import ResultsWave1.P6.Skel.L02_aff_eval_sum
import ResultsWave1.P6.Skel.L03_vt_aff

/-!
# Skeleton lemma L04: `chi_aff`

Group: ray. Difficulty guess: easy. Uses: `aff_eval` (L01_aff_eval), `aff_eval_sum` (L02_aff_eval_sum), `vt_aff` (L03_vt_aff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L04_chi_aff.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- The real `χ_i(S)` of `v_t` at the evaluated state is the evaluation of the symbolic `achi`.

**Proof hint.** `unfold chi achi evalSt`; `split_ifs` (the condition `i ∈ st.P` is the same on both sides). First branch: `rfl`. Second: rewrite the right side with `(aff_eval _ _ _ t).2.2.1` (divN), `(aff_eval _ _ _ t).2.1` (sub), `aff_eval_sum` and `vt_aff`. -/
theorem chi_aff (st : State 6 Aff) (t : ℝ) (S : Finset (Fin 6)) (i : Fin 6) :
    chi (vt t) (evalSt st t) S i = Aff.eval (achi st S i) t := by
  have hsub : ∀ f g : Aff, Aff.eval (f - g) t = Aff.eval f t - Aff.eval g t := by
    intro f g; simp only [Aff.eval, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub]; ring
  have hsumE : ∀ (s : Finset (Fin 6)) (γ : Fin 6 → Aff),
      Aff.eval (∑ j ∈ s, γ j) t = ∑ j ∈ s, Aff.eval (γ j) t := by
    intro s γ
    simp only [Aff.eval, Prod.fst_sum, Prod.snd_sum, Rat.cast_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
  have hdiv : ∀ (f : Aff) (c : ℕ), Aff.eval (Aff.divN f c) t = Aff.eval f t / (c : ℝ) := by
    intro f c
    simp only [Aff.eval, Aff.divN]
    push_cast
    ring
  simp only [chi, achi, evalSt]
  split_ifs with h
  · rfl
  · rw [hdiv, hsub, hsumE, vt_aff t S]

end P6.Skel

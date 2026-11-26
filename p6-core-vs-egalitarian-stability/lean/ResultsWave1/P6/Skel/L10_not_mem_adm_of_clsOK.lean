import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L01_aff_eval
import ResultsWave1.P6.Skel.L02_aff_eval_sum
import ResultsWave1.P6.Skel.L03_vt_aff
import ResultsWave1.P6.Skel.L04_chi_aff
import ResultsWave1.P6.Skel.L06_posOn_sound

/-!
# Skeleton lemma L10: `not_mem_adm_of_clsOK`

Group: ray. Difficulty guess: medium. Uses: `aff_eval` (L01_aff_eval), `aff_eval_sum` (L02_aff_eval_sum), `vt_aff` (L03_vt_aff), `chi_aff` (L04_chi_aff), `posOn_sound` (L06_posOn_sound).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L10_not_mem_adm_of_clsOK.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- A coalition with a correct `outDom` or `outSum` class is not in `A^k` at any `t ∈ I`.

**Proof hint.** `cases c` (the `isIn` case contradicts `hc`). `intro hmem; unfold adm at hmem; rw [Finset.mem_filter] at hmem`; get `⟨_, _, hsum, hmax⟩`. `outDom i T`: from `h` get `i ∈ S`, `i ∈ ofMask T` and `posOn` of the difference; by `posOn_sound` and `(aff_eval ..).2.1`, `Aff.eval (achi st S i) t < Aff.eval (achi st (ofMask T) i) t`; rewrite with `chi_aff`; and `chi .. (ofMask T) i ≤ mx .. i` by `Finset.le_sup'` (unfold `mx`; the filter contains `ofMask T`). With `hmax i hi` this is a contradiction (`linarith`). `outSum`: `h` is an `||`; in each case `posOn_sound` gives `Aff.eval (sumChi st S) t ≠ Aff.eval (vAff S) t`, while `hsum`, `chi_aff`, `aff_eval_sum` and `vt_aff` give equality. -/
theorem not_mem_adm_of_clsOK {I : Itv} {st : State 6 Aff} {mw : List ℕ}
    {S : Finset (Fin 6)} {c : Cls} {t : ℝ} (h : clsOK I st mw S c = true)
    (hc : c ≠ Cls.isIn) (ht : I.Mem t) : S ∉ adm (vt t) (evalSt st t) := by
  have hsub : ∀ f g : Aff, Aff.eval (f - g) t = Aff.eval f t - Aff.eval g t := by
    intro f g; simp only [Aff.eval, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub]; ring
  have hsumE : ∀ (s : Finset (Fin 6)) (γ : Fin 6 → Aff),
      Aff.eval (∑ j ∈ s, γ j) t = ∑ j ∈ s, Aff.eval (γ j) t := by
    intro s γ
    simp only [Aff.eval, Prod.fst_sum, Prod.snd_sum, Rat.cast_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
  cases c with
  | isIn => exact absurd rfl hc
  | outDom i T =>
    simp only [clsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hiS, hiT⟩, hpos⟩ := h
    intro hmem
    simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, _, hmax⟩ := hmem
    have hlt := posOn_sound hpos ht
    rw [hsub] at hlt
    have hle : chi (vt t) (evalSt st t) (ofMask T) i ≤ mx (vt t) (evalSt st t) i := by
      unfold mx
      exact Finset.le_sup' (fun T' => chi (vt t) (evalSt st t) T' i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩)
    have hmi := hmax i hiS
    rw [chi_aff] at hle hmi
    linarith
  | outSum =>
    simp only [clsOK, Bool.or_eq_true] at h
    intro hmem
    simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, hsum, _⟩ := hmem
    have hEq : Aff.eval (sumChi st S) t = Aff.eval (vAff S) t := by
      rw [← vt_aff t S, ← hsum]
      simp only [sumChi]
      rw [hsumE]
      exact Finset.sum_congr rfl (fun i _ => (chi_aff st t S i).symm)
    rcases h with h | h
    · have := posOn_sound h ht
      rw [hsub] at this
      linarith
    · have := posOn_sound h ht
      rw [hsub] at this
      linarith

end P6.Skel

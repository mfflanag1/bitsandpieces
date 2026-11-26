import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L03_vt_aff

/-!
# Skeleton lemma L20: `vt_univ_zero`

Group: ray. Difficulty guess: easy. Uses: `vt_aff` (L03_vt_aff).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L20_vt_univ_zero.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- `v_t(N) = 4 + 2t` (l. 520) and `v_0 = w`.

**Proof hint.** (1) `rw [vt_aff]`; `vAff univ = (4, 2)` by `decide +kernel`; `simp [Aff.eval]`, `norm_num`/`ring`. (2) `funext S; rw [vt_aff, w_eq_cast]; simp [Aff.eval, vAff, castGame]`. -/
theorem vt_univ_zero : (∀ t : ℝ, vt t univ = 4 + 2 * t) ∧ vt 0 = w := by
  have hv : vAff univ = (4, 2) := by decide +kernel
  refine ⟨fun t => ?_, ?_⟩
  · rw [vt_aff, hv]
    norm_num [Aff.eval]
  · funext S
    rw [vt_aff, w_eq_cast]
    simp [Aff.eval, vAff, castGame]

end P6.Skel

import ResultsWave1.P6.Skel.Defs

/-! # Lemma L02: `aff_eval_sum` -/

namespace P6.Skel

open Finset P6

/-- Evaluation of affine functions commutes with finite sums.

**Proof hint.** `classical`; `induction s using Finset.induction_on` with `Finset.sum_insert`; the step is `Aff.eval (g a + x) t = Aff.eval (g a) t + Aff.eval x t` (unfold `Aff.eval`, `Prod.fst_add`, `Prod.snd_add`, `push_cast`, `ring`). Alternatively: `simp only [Aff.eval, Prod.fst_sum, Prod.snd_sum]; push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]`. -/
theorem aff_eval_sum {ι : Type*} (s : Finset ι) (g : ι → Aff) (t : ℝ) :
    Aff.eval (∑ j ∈ s, g j) t = ∑ j ∈ s, Aff.eval (g j) t := by
  simp only [Aff.eval, Prod.fst_sum, Prod.snd_sum]
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]

end P6.Skel

import ResultsWave1.P6.Skel.Defs

/-! # Lemma L01: `aff_eval` -/

namespace P6.Skel

open Finset P6

/-- Evaluation of affine functions commutes with `+`, `-`, division by a natural number, and `0`.

**Proof hint.** `simp only [Aff.eval, Aff.divN, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]`, then `push_cast` and `ring` for each part (`refine ⟨?_, ?_, ?_, ?_⟩`). The division part is a ring identity `a/c + b/c * t = (a + b t)/c` (valid also for `c = 0`), so `ring` closes it after `push_cast`. -/
theorem aff_eval (f g : Aff) (c : ℕ) (t : ℝ) :
    Aff.eval (f + g) t = Aff.eval f t + Aff.eval g t ∧
    Aff.eval (f - g) t = Aff.eval f t - Aff.eval g t ∧
    Aff.eval (Aff.divN f c) t = Aff.eval f t / (c : ℝ) ∧
    Aff.eval (0 : Aff) t = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Aff.eval, Prod.fst_add, Prod.snd_add]; push_cast; ring
  · simp only [Aff.eval, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  · simp only [Aff.eval, Aff.divN]; push_cast; ring
  · simp [Aff.eval]

end P6.Skel

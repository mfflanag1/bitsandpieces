import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L25: `translate_sets`

Group: lemma. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L25_translate_sets.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- **Lemma 2** (l. 207), set form: `Core(w + c) = Core(w) + c` and `I(w + c) = I(w) + c`.

**Proof hint.** `constructor <;> ext y <;> constructor`. (⊆) take `x = y - c`: `mem_core_translate` (resp. `mem_imputation_translate`) with `y - c + c = y` (`sub_add_cancel`). (⊇) `rintro ⟨x, hx, rfl⟩; exact mem_core_translate.mpr hx`. -/
theorem translate_sets {n : ℕ} (w : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    Core (translate w c) = (fun x => x + c) '' Core w ∧
      Imputation (translate w c) = (fun x => x + c) '' Imputation w := by
  refine ⟨?_, ?_⟩
  · ext y
    constructor
    · intro h
      refine ⟨y - c, ?_, sub_add_cancel y c⟩
      have key := (mem_core_translate (w := w) (c := c) (x := y - c))
      rw [sub_add_cancel] at key
      exact key.mp h
    · rintro ⟨x, hx, rfl⟩
      exact mem_core_translate.mpr hx
  · ext y
    constructor
    · intro h
      refine ⟨y - c, ?_, sub_add_cancel y c⟩
      have key := (mem_imputation_translate (w := w) (c := c) (x := y - c))
      rw [sub_add_cancel] at key
      exact key.mp h
    · rintro ⟨x, hx, rfl⟩
      exact mem_imputation_translate.mpr hx

end P6.Skel

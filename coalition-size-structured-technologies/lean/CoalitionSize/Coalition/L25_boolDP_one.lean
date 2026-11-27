import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L25: `boolDP_one`

Group: bridge. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L25_boolDP_one.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Single-owner destruction-proofness in the form of the `dp` field of `FanoK3.Admissible`.

**Proof hint.** Apply `h P (Function.update P i R) {i}` (`Finset.card_singleton`); the subset condition holds at `i` by `hR` and elsewhere by `Function.update_of_ne`; outside `{i}` the update does nothing (`Function.update_of_ne`); `Finset.sum_singleton`. -/
theorem boolDP_one {y : FanoK3.Profile → Fin 5 → ℝ} (h : BoolDP 1 y) (P : FanoK3.Profile) (i : Fin 5)
    (R : FanoK3.Report) (hR : ∀ r, R r = true → P i r = true) :
    y (Function.update P i R) i ≤ y P i := by
  have h1 : ∀ j r, Function.update P i R j r = true → P j r = true := by
    intro j r hj
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hj
      exact hR r hj
    · rw [Function.update_of_ne hji] at hj
      exact hj
  have h2 : ∀ j, j ∉ ({i} : Finset (Fin 5)) → Function.update P i R j = P j := by
    intro j hj
    have hji : j ≠ i := fun h' => hj (by rw [h']; exact Finset.mem_singleton_self i)
    exact Function.update_of_ne hji _ _
  have key := h P (Function.update P i R) {i} (by simp) h1 h2
  rw [Finset.sum_singleton, Finset.sum_singleton] at key
  exact key

end Coalition

import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Lemma L30: `sel_eq_triple`

Group: reduced. Difficulty guess: medium. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- A nonempty set of at most three indices is `{i, j, k}` with `i ≤ j ≤ k` (repeats allowed).

**Proof hint.** `interval_cases` on `sel.card` (it is `1`, `2` or `3`; `Finset.card_pos`). Use
`Finset.card_eq_one`, `Finset.card_eq_two`, `Finset.card_eq_three`, then sort the elements with
`le_total` (for two elements `x, y`: `(x, y, y)` or `(y, x, x)`; for three, the six orders).
Membership: `inSel`, `Finset.mem_insert`, `Finset.mem_singleton`. -/
theorem sel_eq_triple {L : ℕ} (sel : Finset (Fin L)) (hne : sel.Nonempty) (h3 : sel.card ≤ 3) :
    ∃ i j k : Fin L, i ≤ j ∧ j ≤ k ∧ ∀ a, a ∈ sel ↔ inSel i j k a := by
  have hc : sel.card = 1 ∨ sel.card = 2 ∨ sel.card = 3 := by
    have := Finset.card_pos.mpr hne
    omega
  rcases hc with h | h | h
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨a, a, a, le_rfl, le_rfl, fun x => by simp only [Finset.mem_singleton, inSel, or_self]⟩
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h
    rcases le_total a b with h1 | h1
    · refine ⟨a, b, b, h1, le_rfl, fun x => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto
    · refine ⟨b, a, a, h1, le_rfl, fun x => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
      first
      | (refine ⟨a, b, c, ?_, ?_, ?_⟩ <;> first | assumption | (simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto))
      | (refine ⟨a, c, b, ?_, ?_, ?_⟩ <;> first | assumption | (simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto))
      | (refine ⟨b, a, c, ?_, ?_, ?_⟩ <;> first | assumption | (simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto))
      | (refine ⟨b, c, a, ?_, ?_, ?_⟩ <;> first | assumption | (simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto))
      | (refine ⟨c, a, b, ?_, ?_, ?_⟩ <;> first | assumption | (simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto))
      | (refine ⟨c, b, a, ?_, ?_, ?_⟩ <;> first | assumption | (simp only [Finset.mem_insert, Finset.mem_singleton, inSel] <;> tauto))

end CarrierSkel

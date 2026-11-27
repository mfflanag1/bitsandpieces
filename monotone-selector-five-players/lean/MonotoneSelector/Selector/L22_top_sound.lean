import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L21_dom_sound

/-!
# Lemma L22: `top_sound`

Group: dom. Uses: `dom_sound` (L21_dom_sound).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 (i): "replacing `a` by `b` does not lower the excess"; the relation is acyclic.

**Proof hint.** First prove the one-step fact for `stepUp`: for `a < 5`, `stepUp .. S a < 5` and `τ_a ≤ τ_{stepUp a}`. `unfold stepUp`; case on `List.find? (beats ..) (List.range 5)`: `none` gives `a` (`le_refl`); `some b` gives `b ∈ List.range 5` (`List.mem_of_find?_eq_some`) and `beats .. a b = true` (`List.find?_some`), hence `dom .. a b = true`, then `dom_sound`. `top` is five `stepUp`s: chain with `le_trans`. -/
theorem top_sound (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (istar : Fin 5) (j : Fin 2)
    (v : Fin 5 → Finset (Fin 5) → ℝ) (hP1 : (k23 v (topoOf Bm)).P1)
    (hP2 : (k23 v (topoOf Bm)).P2) (hG : v (r j) univ ≤ v (r j.rev) univ)
    (S a : ℕ) (hS : S < 32) (ha : a < 5) :
    top Bm istar.val j.val S a < 5 ∧
      tau v istar j (fin5 a) (ofMask S) ≤
        tau v istar j (fin5 (top Bm istar.val j.val S a)) (ofMask S) := by
  have step : ∀ a : ℕ, a < 5 →
      stepUp Bm istar.val j.val S a < 5 ∧
      tau v istar j (fin5 a) (ofMask S) ≤
        tau v istar j (fin5 (stepUp Bm istar.val j.val S a)) (ofMask S) := by
    intro a ha
    unfold stepUp
    cases hf : (List.range 5).find? (beats Bm istar.val j.val S a) with
    | none => simp [ha]
    | some b =>
      have hb : b ∈ List.range 5 := List.mem_of_find?_eq_some hf
      have hbeat : beats Bm istar.val j.val S a b = true := List.find?_some hf
      have hb5 : b < 5 := List.mem_range.mp hb
      have hd : dom Bm istar.val j.val S a b = true := by
        unfold beats at hbeat
        simp only [Bool.and_eq_true] at hbeat
        exact hbeat.1.2
      exact ⟨by simpa using hb5, by
        simpa using dom_sound Bm hB istar j v hP1 hP2 hG S a b hS ha hb5 hd⟩
  unfold top
  obtain ⟨h1, t1⟩ := step a ha
  obtain ⟨h2, t2⟩ := step _ h1
  obtain ⟨h3, t3⟩ := step _ h2
  obtain ⟨h4, t4⟩ := step _ h3
  obtain ⟨h5, t5⟩ := step _ h4
  exact ⟨h5, t1.trans (t2.trans (t3.trans (t4.trans t5)))⟩

end Selector

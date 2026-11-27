import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L19_base_sound

/-!
# Lemma L20: `reach_sound`

Group: dom. Uses: `base_sound` (L19_base_sound).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 (i): "follows from (P1) and (P2) by transitivity".

**Proof hint.** Induction on `n` generalizing `a`. `reach _ _ 0 a b = Nat.beq a b` (then `a = b`); step: `Bool.or_eq_true`, `List.any_eq_true`: either `a = b` or some `m` with `base Bm S a m` and `reach n m b`; chain `base_sound` and the IH with `le_trans`. -/
theorem reach_sound (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (v : Fin 5 → Finset (Fin 5) → ℝ)
    (hP1 : (k23 v (topoOf Bm)).P1) (hP2 : (k23 v (topoOf Bm)).P2) (S : ℕ) (hS : S < 32)
    (n a b : ℕ) (h : reach Bm S n a b = true) :
    v (fin5 a) (ofMask S) ≤ v (fin5 b) (ofMask S) := by
  induction n generalizing a with
  | zero =>
    simp only [reach] at h
    have := Nat.eq_of_beq_eq_true h
    subst this; exact le_refl _
  | succ n ih =>
    simp only [reach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨m, -, hbase, hr⟩
    · have := Nat.eq_of_beq_eq_true h
      subst this; exact le_refl _
    · exact le_trans (base_sound Bm hB v hP1 hP2 S a m hS hbase) (ih m hr)

end Selector

import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L06_supMask_iff
import MonotoneSelector.Selector.L09_blk_lt
import MonotoneSelector.Selector.L10_fin5_facts

/-!
# Lemma L19: `base_sound`

Group: dom. Uses: `supMask_iff` (L06_supMask_iff), `blk_lt` (L09_blk_lt), `fin5_facts` (L10_fin5_facts).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 (i) Domination: `v^a(S) ≤ v^b(S)` follows from (P1), (P2) on one arc.

**Proof hint.** `unfold base at h`; `Bool.or_eq_true`, `Bool.and_eq_true`, `Nat.blt_eq`, `Nat.ble_eq`. Case 1 (`a < 2 ≤ b < 5`): arc `e = (⟨a,_⟩, ⟨b-2,_⟩)`; if `B e ⊆ ofMask S` use `hP1 e`, else `(hP2 e).le`; rewrite `fin5 a = r _`, `fin5 b = q _` (`fin5_facts`, with `2 + (b-2) = b`). Case 2 (`2 ≤ a < 5`, `b < 2`, `S ⊉ B_{b,a-2}`): `supMask_iff` + `blk_lt` give `¬ B e ⊆ ofMask S` for `e = (⟨b,_⟩, ⟨a-2,_⟩)`, so `hP2 e` is an equality. -/
theorem base_sound (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (v : Fin 5 → Finset (Fin 5) → ℝ)
    (hP1 : (k23 v (topoOf Bm)).P1) (hP2 : (k23 v (topoOf Bm)).P2) (S a b : ℕ) (hS : S < 32)
    (h : base Bm S a b = true) : v (fin5 a) (ofMask S) ≤ v (fin5 b) (ofMask S) := by
  unfold base at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨ha, hb2⟩, hb5⟩ | ⟨⟨⟨ha2, ha5⟩, hb⟩, hsup⟩
  · have e1 : fin5 a = r ⟨a, ha⟩ := (fin5_facts).2.1 ⟨a, ha⟩
    have e2 : fin5 b = q ⟨b - 2, by omega⟩ := by
      have := (fin5_facts).2.2.1 ⟨b - 2, by omega⟩
      rwa [show 2 + (b - 2) = b by omega] at this
    rw [e1, e2]
    by_cases hsub : topoOf Bm ⟨a, ha⟩ ⟨b - 2, by omega⟩ ⊆ ofMask S
    · exact hP1 (⟨a, ha⟩, ⟨b - 2, by omega⟩) _ hsub
    · exact (hP2 (⟨a, ha⟩, ⟨b - 2, by omega⟩) _ hsub).le
  · have e1 : fin5 a = q ⟨a - 2, by omega⟩ := by
      have := (fin5_facts).2.2.1 ⟨a - 2, by omega⟩
      rwa [show 2 + (a - 2) = a by omega] at this
    have e2 : fin5 b = r ⟨b, hb⟩ := (fin5_facts).2.1 ⟨b, hb⟩
    rw [e1, e2]
    have hnot : ¬ topoOf Bm ⟨b, hb⟩ ⟨a - 2, by omega⟩ ⊆ ofMask S := by
      intro hsub
      have := (supMask_iff S (blk Bm b (a - 2)) hS (blk_lt Bm hB b (a - 2))).2 hsub
      simp [this] at hsup
    exact (hP2 (⟨b, hb⟩, ⟨a - 2, by omega⟩) _ hnot).symm.le

end Selector

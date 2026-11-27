import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L14_wit_rows
import MonotoneSelector.Selector.L15_p_rows
import MonotoneSelector.Selector.L16_g_row

/-!
# Lemma L17: `rowOf_sound`

Group: rows. Uses: `wit_rows` (L14_wit_rows), `p_rows` (L15_p_rows), `g_row` (L16_g_row).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 / verifier step (4): every row rebuilt from a valid label is `≤ 0` or `= 0` on `K_j`.

**Proof hint.** `obtain ⟨hP1, hP2, hG, hx⟩ := hc`. `unfold rowOf at h`; case on `code % 8` (`have : code % 8 < 8 := Nat.mod_lt _ (by norm_num)`, `interval_cases` on it, or `split at h`). In each kind the guard is a `Bool` conjunction (`Bool.and_eq_true`, `Nat.blt_eq`, `Nat.beq_eq`; `cond_true/false`), `h` gives `ineq` and `f` by `Option.some.inj`/`Prod.mk.inj`. Kinds 0,1,2: `wit_rows` (with `code / 64 % 32 < 32`, `code / 2048 < 32` from the guard); 3,4: `p_rows`; 5: `g_row` (the guard gives `code / 8 % 8 = j.val`). -/
theorem rowOf_sound (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (j : Fin 2)
    (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ) (hc : ConePoint Bm j v x)
    (code : ℕ) (ineq : Bool) (f : Form) (h : rowOf Bm j.val code = some (ineq, f)) :
    (ineq = true → evalF (famVal v x) f ≤ 0) ∧ (ineq = false → evalF (famVal v x) f = 0) := by
  obtain ⟨hP1, hP2, hG, hx⟩ := hc
  unfold rowOf at h
  have hk : code % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize code % 8 = kind at h hk
  interval_cases kind
  all_goals simp only [] at h
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Nat.blt_eq] at hc
      exact ⟨by simp, fun _ => (wit_rows v x hx (code / 8 % 8) (code / 64 % 32) 0 hc
        (Nat.mod_lt _ (by norm_num)) (by norm_num)).1⟩
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Nat.blt_eq] at hc
      exact ⟨by simp, fun _ => (wit_rows v x hx (code / 8 % 8) (code / 64 % 32) 0 hc
        (Nat.mod_lt _ (by norm_num)) (by norm_num)).2.1⟩
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      exact ⟨fun _ => (wit_rows v x hx (code / 8 % 8) (code / 64 % 32) (code / 2048) hc.1
        (Nat.mod_lt _ (by norm_num)) hc.2).2.2, by simp⟩
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      exact ⟨fun _ => (p_rows Bm hB v x hP1 hP2 (code / 8 % 8) (code / 64 % 32) (code / 2048)
        hc.1.1.1 hc.1.1.2 hc.1.2).1 hc.2, by simp⟩
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
      exact ⟨by simp, fun _ => (p_rows Bm hB v x hP1 hP2 (code / 8 % 8) (code / 64 % 32) (code / 2048)
        hc.1.1.1 hc.1.1.2 hc.1.2).2 hc.2⟩
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨fun _ => g_row v x j hG, by simp⟩
  · simp at h
  · simp at h

end Selector

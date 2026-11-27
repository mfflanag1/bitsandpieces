import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L05_bit_iff_mem
import MonotoneSelector.Selector.L08_ofMask_ne
import MonotoneSelector.Selector.L27_fracSum_spec
import MonotoneSelector.Selector.L28_sum_lamOf

/-!
# Lemma L29: `vertexOK_inLambda`

Group: vertex. Uses: `bit_iff_mem` (L05_bit_iff_mem), `ofMask_ne` (L08_ofMask_ne), `fracSum_spec` (L27_fracSum_spec), `sum_lamOf` (L28_sum_lamOf).
-/

namespace Selector

open Finset PaddingHC

private theorem sum_filter_aux (l : List (ℕ × ℕ × ℕ)) (p : ℕ) :
    (l.map (fun e => (e.2.1 : ℝ) / e.2.2 * if bit e.1 p = true then 1 else 0)).sum =
      ((l.filter (fun e => bit e.1 p)).map (fun e => (e.2.1 : ℝ) / e.2.2)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases hb : bit e.1 p = true
    · rw [List.map_cons, List.sum_cons, List.filter_cons_of_pos (by simpa using hb), List.map_cons,
        List.sum_cons, ih]
      simp [hb]
    · rw [List.map_cons, List.sum_cons, List.filter_cons_of_neg (by simpa using hb), ih]
      simp [hb]

/-- Section 2: the listed vertices lie in `Λ` (verifier step (1), partly).

**Proof hint.** `simp only [vertexOK, Bool.and_eq_true, List.all_eq_true] at h`. (i) `lamOf l S ≥ 0`: a sum of `num/den ≥ 0` (`List.sum_nonneg`). (ii), (iii): no entry has `ofMask e.1 = ∅` or `= univ` (`ofMask_ne`, since `1 ≤ e.1 ≤ 30`), so the filter is empty. (iv) For `i : Fin 5`: `∑ S ∈ univ.filter (i ∈ ·), lamOf l S = ∑ S, lamOf l S * (if i ∈ S then 1 else 0)` (`Finset.sum_filter`), `= Σ_{e ∈ l, i ∈ ofMask e.1} num/den` by `sum_lamOf`; that is the `fracSum` of the filtered list (`bit_iff_mem` to match the filter, `List.sum_map_ite`/`List.filter` lemmas), and `fracSum_spec` with `r.1 = r.2` gives `1`. -/
theorem vertexOK_inLambda (l : List (ℕ × ℕ × ℕ)) (h : vertexOK l = true) :
    InLambda (lamOf l) := by
  simp only [vertexOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hent : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ 30 ∧ 0 < e.2.1 ∧ 0 < e.2.2 := by
    intro e he
    have := h1 e he
    simpa [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    unfold lamOf
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    positivity
  · unfold lamOf
    have : l.filter (fun e => decide (ofMask e.1 = ∅)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have := hent e he
      simpa using (ofMask_ne e.1 this.1 this.2.1).1
    rw [this]; simp
  · unfold lamOf
    have : l.filter (fun e => decide (ofMask e.1 = univ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have := hent e he
      simpa using (ofMask_ne e.1 this.1 this.2.1).2
    rw [this]; simp
  · intro i
    have hsum := sum_lamOf l (fun S => if i ∈ S then (1 : ℝ) else 0)
    rw [Finset.sum_filter]
    have hcongr : ∀ S : Finset (Fin 5), (if i ∈ S then lamOf l S else 0) =
        lamOf l S * (if i ∈ S then 1 else 0) := by
      intro S; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun S _ => hcongr S), hsum]
    have hb : ∀ e : ℕ × ℕ × ℕ, (i ∈ ofMask e.1) ↔ bit e.1 i.val = true := by
      intro e
      have := bit_iff_mem e.1 i.val i.isLt
      simpa only [Fin.eta] using this.symm
    simp only [hb]
    rw [sum_filter_aux l i.val]
    have hp := h2 i.val (List.mem_range.2 i.isLt)
    simp only [Nat.beq_eq] at hp
    obtain ⟨hpos, hval⟩ := fracSum_spec ((l.filter (fun e => bit e.1 i.val)).map (fun e => e.2))
      (by
        intro x hx
        simp only [List.mem_map, List.mem_filter] at hx
        obtain ⟨e, ⟨he, _⟩, rfl⟩ := hx
        exact (hent e he).2.2.2)
    rw [hp, div_self (by exact_mod_cast hpos.ne')] at hval
    rw [hval]
    simp [List.map_map, Function.comp_def]

end Selector

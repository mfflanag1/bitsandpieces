import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L22_top_sound
import MonotoneSelector.Selector.L23_undomTable_lt
import MonotoneSelector.Selector.L24_mem_prodLists
import MonotoneSelector.Selector.L30_exact_witness
import MonotoneSelector.Selector.L33_case_of_cert
import MonotoneSelector.Selector.L34_sum_le_top
import MonotoneSelector.Selector.L35_const_case

/-!
# Lemma L36: `caseOK_of_req`

Group: case. Uses: `top_sound` (L22_top_sound), `undomTable_lt` (L23_undomTable_lt), `mem_prodLists` (L24_mem_prodLists), `exact_witness` (L30_exact_witness), `case_of_cert` (L33_case_of_cert), `sum_le_top` (L34_sum_le_top), `const_case` (L35_const_case).
-/

namespace Selector

open Finset PaddingHC

private lemma vok (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true) :
    ∀ e ∈ l, e.1 < 32 ∧ 0 < e.2.1 ∧ 0 < e.2.2 := by
  intro e he
  unfold vertexOK at hl
  rw [Bool.and_eq_true] at hl
  have h1 := List.all_eq_true.1 hl.1 e he
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  omega

/-- Section 4.1: domination (i) + single-game cases (ii) + certificates for the rest give the case `(j, λ)`.

**Proof hint.** `intro v hex hP1 hP2 hG ch`. Witnesses: `choose x hx using fun a => exact_witness (v a) (hex a)`; then `ConePoint Bm j v x`. Put `chl := l.map (fun e => top Bm istar.val j.val e.1 (ch (ofMask e.1)).val)`; `sum_le_top` bounds the goal by the `chl` sum. If `multi chl = false`: `const_case`. Otherwise `chl ∈ reqChoices ..`: `List.mem_filter` and `mem_prodLists` with `List.Forall₂` built from `htop` (`topOK`: `List.all_eq_true`, `List.contains` ↔ `∈`, at `S = e.1 < 32`, `a < 5`); get `c` from `hreq`, then `case_of_cert` (entries `< 5` by `undomTable_lt` or `top_sound`). Paper: "it suffices to check choices that use only undominated games", and single-game cases are `≤ 0`. -/
theorem caseOK_of_req (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (istar : Fin 5) (j : Fin 2)
    (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true)
    (htop : topOK Bm istar.val j.val (undomTable Bm istar.val j.val) = true)
    (hreq : ∀ ch ∈ reqChoices (undomTable Bm istar.val j.val) l,
      ∃ c, certOK Bm istar.val j.val l ch c = true) :
    CaseOK Bm istar j l := by
  intro v hex hP1 hP2 hG ch
  choose x hx using fun a => exact_witness (v a) (hex a)
  have hc : ConePoint Bm j v x := ⟨hP1, hP2, hG, fun a S => hx a S⟩
  have hle := sum_le_top Bm hB istar j v hP1 hP2 hG l hl ch
  set chl : List ℕ := l.map (fun e => top Bm istar.val j.val e.1 (ch (ofMask e.1)).val) with hchl
  have hlen : l.length = chl.length := by simp [hchl]
  have hch : ∀ a ∈ chl, a < 5 := by
    intro a ha
    simp only [hchl, List.mem_map] at ha
    obtain ⟨e, he, rfl⟩ := ha
    exact (top_sound Bm hB istar j v hP1 hP2 hG e.1 _ (vok l hl e he).1 (ch _).isLt).1
  refine le_trans hle ?_
  by_cases hm : multi chl = true
  · have hmem : chl ∈ reqChoices (undomTable Bm istar.val j.val) l := by
      unfold reqChoices
      rw [List.mem_filter]
      refine ⟨mem_prodLists _ _ ?_, hm⟩
      rw [hchl, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro e he
      have hv := vok l hl e he
      unfold topOK at htop
      have h1 := List.all_eq_true.1 htop e.1 (List.mem_range.2 hv.1)
      have h2 := List.all_eq_true.1 h1 (ch (ofMask e.1)).val (List.mem_range.2 (ch _).isLt)
      simpa using h2
    obtain ⟨c, hcc⟩ := hreq chl hmem
    exact case_of_cert Bm hB istar j v x hc l hl chl hlen hch c hcc
  · exact const_case v hex istar j l hl chl hlen (by simpa using hm)

end Selector

import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L28_sum_lamOf
import MonotoneSelector.Selector.L29_vertexOK_inLambda
import MonotoneSelector.Selector.L32_single_game

/-!
# Lemma L35: `const_case`

Group: case. Uses: `sum_lamOf` (L28_sum_lamOf), `vertexOK_inLambda` (L29_vertexOK_inLambda), `single_game` (L32_single_game).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 (ii): choices using one game only.

**Proof hint.** `multi chl = false` means every entry equals `b := chl.headD 0` (`List.any_eq_false`, `Nat.beq_eq`). So `fin5 p.2 = fin5 b` on the zip (`List.of_mem_zip`), the sum is `Σ_{e ∈ l} num/den * τ_{fin5 b}(ofMask e.1)` (induction on `l`, `chl` or `List.map_congr_left`), which is `Σ_S lamOf l S * τ_{fin5 b}(S)` by `sum_lamOf`. Conclude with `single_game` and `vertexOK_inLambda`. -/
theorem const_case (v : Fin 5 → Finset (Fin 5) → ℝ) (hex : ∀ a, Exact (v a)) (istar : Fin 5)
    (j : Fin 2) (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true) (chl : List ℕ)
    (hlen : l.length = chl.length) (hmulti : multi chl = false) :
    ((l.zip chl).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 p.2) (ofMask p.1.1))).sum ≤ v (r j) univ := by
  obtain ⟨b, hb⟩ : ∃ b, b = chl.headD 0 := ⟨_, rfl⟩
  have hall : ∀ a ∈ chl, a = b := by
    intro a ha
    unfold multi at hmulti
    have := List.all_eq_true.1 (by simpa using hmulti : chl.all (fun a => !(!Nat.beq a (chl.headD 0)) ) = true) a ha
    rw [hb]
    simpa using this
  have h1 : (l.zip chl).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 p.2) (ofMask p.1.1)) =
      (l.zip chl).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 b) (ofMask p.1.1)) := by
    apply List.map_congr_left
    intro p hp
    rw [hall p.2 (List.of_mem_zip hp).2]
  have h2 : (l.zip chl).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 b) (ofMask p.1.1)) =
      l.map (fun e => ((e.2.1 : ℝ) / e.2.2) * tau v istar j (fin5 b) (ofMask e.1)) := by
    have := List.map_fst_zip (l₁ := l) (l₂ := chl) (by omega)
    conv_rhs => rw [← this]
    rw [List.map_map]
    rfl
  rw [h1, h2, ← sum_lamOf l (fun S => tau v istar j (fin5 b) S)]
  exact single_game v istar j (fin5 b) (hex _) (lamOf l) (vertexOK_inLambda l hl)

end Selector

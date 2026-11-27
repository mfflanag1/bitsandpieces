import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L13: `exists_small_t`

Group: lex. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Finitely many strict inequalities survive a small step: some `t > 0` has `t b_k ≤ a_k` whenever `a_k > 0`.

**Proof hint.** Induction on `s` (`Finset.induction_on`), or take `t = min_k a_k / (|b_k| + 1)` via `Finset.inf'` when `s` is nonempty (`t = 1` when empty). Key inequality: `t * b ≤ t * |b| ≤ a`. -/
theorem exists_small_t {α : Type} (s : Finset α) (a b : α → ℝ) (ha : ∀ k ∈ s, 0 < a k) :
    ∃ t : ℝ, 0 < t ∧ ∀ k ∈ s, t * b k ≤ a k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert k s hk ih =>
    obtain ⟨t, ht, h⟩ := ih (fun k' hk' => ha k' (Finset.mem_insert_of_mem hk'))
    have hak := ha k (Finset.mem_insert_self _ _)
    refine ⟨min t (a k / (|b k| + 1)), lt_min ht (by positivity), ?_⟩
    intro k' hk'
    have hm1 : min t (a k / (|b k| + 1)) ≤ t := min_le_left _ _
    have hm2 : min t (a k / (|b k| + 1)) ≤ a k / (|b k| + 1) := min_le_right _ _
    have hm0 : 0 < min t (a k / (|b k| + 1)) := lt_min ht (by positivity)
    rcases Finset.mem_insert.mp hk' with rfl | hk''
    · have h1 : min t (a k' / (|b k'| + 1)) * (|b k'| + 1) ≤ a k' := by
        calc _ ≤ a k' / (|b k'| + 1) * (|b k'| + 1) := by
              apply mul_le_mul_of_nonneg_right hm2; positivity
          _ = a k' := by field_simp
      nlinarith [le_abs_self (b k'), abs_nonneg (b k')]
    · have := h k' hk''
      have hb : b k' ≤ |b k'| := le_abs_self _
      by_cases hbn : 0 ≤ b k'
      · nlinarith [mul_le_mul_of_nonneg_right hm1 hbn]
      · push_neg at hbn
        nlinarith [ha k' (Finset.mem_insert_of_mem hk'')]

end ExactGames.Skel

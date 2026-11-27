import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L54: `lex_of_prefix`

Group: lm. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Lemma 2.3 (l. 246–249): 'Let `k` be the first index with `θ_k(x) ≠ θ_k(y)`. The sums of the first `k-1` entries agree, so `θ_k(x) > θ_k(y)`.'

**Proof hint.** The lists differ (else all prefix sums agree). Let `k` be the least index with `l₁[k] ≠ l₂[k]` (`Nat.find`; it is `< length`). Prefix sums up to `k` agree (`List.take` of equal prefixes; `List.ext_getElem`), and `List.sum_take_succ` at `k + 1` gives `l₂[k] ≤ l₁[k]`, hence `<`. Conclude with `lex_of_first_diff l₂ l₁ k` (`Staged.lean`). -/
theorem lex_of_prefix (l₁ l₂ : List ℝ) (hlen : l₁.length = l₂.length)
    (hle : ∀ k, (l₂.take k).sum ≤ (l₁.take k).sum)
    (hlt : ∃ k, (l₂.take k).sum < (l₁.take k).sum) : l₂ < l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    obtain ⟨k, hk⟩ := hlt
    cases l₂ with
    | nil => simp at hk
    | cons b s => simp at hlen
  | cons a t ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b s =>
      have hb : b ≤ a := by simpa using hle 1
      rcases lt_or_eq_of_le hb with hba | hba
      · exact List.Lex.rel hba
      · subst hba
        have hle' : ∀ k, (s.take k).sum ≤ (t.take k).sum := by
          intro k
          have := hle (k + 1)
          simp only [List.take_succ_cons, List.sum_cons] at this
          linarith
        have hlt' : ∃ k, (s.take k).sum < (t.take k).sum := by
          obtain ⟨k, hk⟩ := hlt
          cases k with
          | zero => simp at hk
          | succ k =>
            refine ⟨k, ?_⟩
            simp only [List.take_succ_cons, List.sum_cons] at hk
            linarith
        have hlen' : t.length = s.length := by simpa using hlen
        exact List.Lex.cons (ih s hlen' hle' hlt')

end ExactGames.Skel

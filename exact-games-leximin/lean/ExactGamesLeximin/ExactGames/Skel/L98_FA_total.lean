import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L101_FA_rows

/-!
# Lemma L98: `FA_total`

Group: famA. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.5 (l. 1173–1177): all rows have total `p + q + 4`.

**Proof hint.** Per row on `range (p+q+2)`: `Π` sums to `p + 2`, `Σ` to `q`, `Σ'` to `q + 2`; `A₃^i`'s `x`-block sums to `p` (`0` at `i`, `2` at `oth i ≠ i`, `1` on the other `p - 2`); `A₄^j`'s `y`-block to `q - 2`. `Finset.sum_add_distrib`, `Finset.sum_ite`, filter cards (`omega`). -/
theorem FA_total (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∀ j, ∑ k ∈ range (p + q + 2), FA.gen p q j k = p + q + 4 := by
  intro j
  obtain ⟨h1, h2, -⟩ := FA_rows p q hp hq
  have a := h1 j
  have b := h2 j
  have e2 : ∑ k ∈ range (p + q + 2), FA.gen p q j k =
      ∑ k ∈ range (p + q), FA.gen p q j k + FA.gen p q j (p + q) + FA.gen p q j (p + q + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have e3 := Finset.sum_range_add_sum_Ico (fun k => FA.gen p q j k) (show p ≤ p + q by omega)
  rw [e2, ← e3]
  linarith

end ExactGames.Skel

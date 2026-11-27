import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L72_F2_third_lb_w
import ExactGamesLeximin.ExactGames.Skel.L73_F2_third_lb_rest

/-!
# Lemma L74: `F2_third_lb`

Group: fam2. Uses: `F2_third_lb_w` (L72_F2_third_lb_w), `F2_third_lb_rest` (L73_F2_third_lb_rest).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2 (l. 920): `v({p₁, a, b} ∪ (K ∖ {κ})) ≥ D(2h-1)` for every generator.

**Proof hint.** `rcases j with a | j`; `fin_cases a` gives `u, z, φ` (`F2_third_lb_rest`); for `.inr j`, `simp only [F2.gen]; split_ifs` gives `w`, `q`, `φ`. -/
theorem F2_third_lb (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∀ κ ∈ F2.K m h, ∀ j, F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, F2.gen m h j k := by
  intro κ hκ j
  rcases j with a | j
  · fin_cases a
    · exact (F2_third_lb_rest m h hm hh κ hκ).1
    · exact (F2_third_lb_rest m h hm hh κ hκ).2.1
    · exact (F2_third_lb_rest m h hm hh κ hκ).2.2.1
  · by_cases hK : j.val ∈ F2.K m h
    · simp only [F2.gen, hK, if_true]
      exact F2_third_lb_w m h hm hh κ hκ j.val hK
    · by_cases hQ : j.val ∈ F2.Q m
      · simp only [F2.gen, hK, hQ, if_true, if_false]
        exact (F2_third_lb_rest m h hm hh κ hκ).2.2.2 j.val hQ
      · simp only [F2.gen, hK, hQ, if_false]
        exact (F2_third_lb_rest m h hm hh κ hκ).2.2.1

end ExactGames.Skel

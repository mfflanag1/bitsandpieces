import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L66_F2_total_uz
import ExactGamesLeximin.ExactGames.Skel.L67_F2_total_wpq
import ExactGamesLeximin.ExactGames.Skel.L68_F2_basic
import ExactGamesLeximin.ExactGames.Skel.L02_envOf_core_exact
import ExactGamesLeximin.ExactGames.Skel.L03_envOf_zero_int

/-!
# Lemma L69: `F2_core`

Group: fam2. Uses: `F2_total_uz` (L66_F2_total_uz), `F2_total_wpq` (L67_F2_total_wpq), `F2_basic` (L68_F2_basic), `envOf_core_exact` (L02_envOf_core_exact), `envOf_zero_int` (L03_envOf_zero_int).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2: Lemma 3.1 applies.

**Proof hint.** `xs (F2.G m h j) univ = ∑ k ∈ range (m+h), F2.gen m h j k` (`Fin.sum_univ_eq_sum_range`). For the total, `rcases j with a | j`: `fin_cases a` (`u`, `z`, `φ`), and for `.inr j` `split_ifs` (`w`, `q`, `φ`). Then `envOf_core_exact`, `envOf_zero_int`. -/
theorem F2_core (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    (∀ j, F2.G m h j ∈ Core (F2.game m h)) ∧ IsExact (F2.game m h) ∧
      ZeroNormalized (F2.game m h) ∧ IntegerValued (F2.game m h) := by
  have hτ : ∀ j, xs (F2.G m h j) univ = F2.D h * (m + 2 * h) := by
    intro j
    have hsum : xs (F2.G m h j) univ = ∑ k ∈ range (m + h), F2.gen m h j k := by
      unfold xs F2.G
      exact Fin.sum_univ_eq_sum_range (fun k => F2.gen m h j k) (m + h)
    rw [hsum]
    obtain ⟨u1, z1⟩ := F2_total_uz m h hm hh
    obtain ⟨w1, p1, q1⟩ := F2_total_wpq m h hm hh
    rcases j with a | j
    · fin_cases a
      · exact u1
      · exact z1
      · exact p1
    · by_cases hK : j.val ∈ F2.K m h
      · simp only [F2.gen, hK, if_true]
        exact w1 j.val hK
      · by_cases hQ : j.val ∈ F2.Q m
        · simp only [F2.gen, hK, hQ, if_true, if_false]
          exact q1 j.val hQ
        · simp only [F2.gen, hK, hQ, if_false]
          exact p1
  obtain ⟨hcore, hexact⟩ := envOf_core_exact (F2.G m h) hτ
  obtain ⟨hz, hint⟩ := envOf_zero_int (F2.G m h)
  obtain ⟨hnn, hzero, hint'⟩ := F2_basic m h hm hh
  exact ⟨hcore, hexact,
    hz (fun j i => hnn j i.val) (fun i => hzero i.val i.isLt),
    hint (fun j i => hint' j i.val)⟩

end ExactGames.Skel

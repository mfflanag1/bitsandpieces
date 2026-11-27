import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L84_F3_total_abc
import ExactGamesLeximin.ExactGames.Skel.L85_F3_total_pq
import ExactGamesLeximin.ExactGames.Skel.L86_F3_basic
import ExactGamesLeximin.ExactGames.Skel.L02_envOf_core_exact
import ExactGamesLeximin.ExactGames.Skel.L03_envOf_zero_int

/-!
# Lemma L87: `F3_core`

Group: fam3. Uses: `F3_total_abc` (L84_F3_total_abc), `F3_total_pq` (L85_F3_total_pq), `F3_basic` (L86_F3_basic), `envOf_core_exact` (L02_envOf_core_exact), `envOf_zero_int` (L03_envOf_zero_int).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3: Lemma 3.1 applies.

**Proof hint.** As `F2_core`: `Fin.sum_univ_eq_sum_range`, `rcases j with a | j`, `fin_cases a`, `split_ifs`. -/
theorem F3_core (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    (∀ j, F3.G m h j ∈ Core (F3.game m h)) ∧ IsExact (F3.game m h) ∧
      ZeroNormalized (F3.game m h) ∧ IntegerValued (F3.game m h) := by
  have hτ : ∀ j, xs (F3.G m h j) univ = m + 3 * h + 1 := by
    intro j
    have hsum : xs (F3.G m h j) univ = ∑ k ∈ range (m + h), F3.gen m h j k := by
      unfold xs F3.G
      exact Fin.sum_univ_eq_sum_range (fun k => F3.gen m h j k) (m + h)
    rw [hsum]
    obtain ⟨a1, b1, c1⟩ := F3_total_abc m h hm hh
    obtain ⟨p1, q1⟩ := F3_total_pq m h hm hh
    rcases j with a | j
    · fin_cases a
      · exact a1
      · exact b1
      · exact c1
      · exact p1
    · by_cases hQ : j.val ∈ F3.Q m
      · simp only [F3.gen, hQ, if_true]
        exact q1 j.val hQ
      · simp only [F3.gen, hQ, if_false]
        exact p1
  obtain ⟨hcore, hexact⟩ := envOf_core_exact (F3.G m h) hτ
  obtain ⟨hz, hint⟩ := envOf_zero_int (F3.G m h)
  obtain ⟨hnn, hzero, hint'⟩ := F3_basic m h hm hh
  exact ⟨hcore, hexact,
    hz (fun j i => hnn j i.val) (fun i => hzero i.val i.isLt),
    hint (fun j i => hint' j i.val)⟩

end ExactGames.Skel

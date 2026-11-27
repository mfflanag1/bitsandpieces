import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L58: `F1_basic`

Group: fam1. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.1 (l. 872–873): the generators are nonnegative and integral, and every coordinate vanishes in one of them.

**Proof hint.** `fin_cases j`; `simp [F1.gen, F1.g1, …]`; all coefficients are `≥ 0` for `m ≥ 4` (`split_ifs`; `have : (4:ℝ) ≤ m := by exact_mod_cast hm`; `linarith`). Zeros: index `k` vanishes in `g¹` for `k ∉ {3, m}`, `k = 3` in `g³`, `k = m` in `g²`. Integers: `⟨m - 1, _⟩` etc. with `push_cast`, or `split_ifs` then `⟨…, by push_cast; ring⟩`. -/
theorem F1_basic (m : ℕ) (hm : 4 ≤ m) :
    (∀ j k, 0 ≤ F1.gen m j k) ∧ (∀ k ≤ m, ∃ j, F1.gen m j k = 0) ∧
      (∀ j k, ∃ z : ℤ, F1.gen m j k = z) := by
  refine ⟨fun j k => ?_, fun k hk => ?_, fun j k => ?_⟩
  · have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
    fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;> split_ifs <;> linarith
  · by_cases h3 : k = 3
    · refine ⟨2, ?_⟩
      have h3m : (3:ℕ) ≠ m := by omega
      simp [F1.gen, F1.g3, h3, h3m]
    · by_cases hmk : k = m
      · refine ⟨1, ?_⟩
        have h2 : m ≠ 2 := by omega
        have h3' : m ≠ 3 := by omega
        simp [F1.gen, F1.g2, hmk, h2, h3']
      · refine ⟨0, ?_⟩
        simp [F1.gen, F1.g1, h3, hmk]
  · fin_cases j
    · refine ⟨(if k = 3 then (m:ℤ) - 1 else 0) + (if k = m then (m:ℤ) - 1 else 0), ?_⟩
      simp [F1.gen, F1.g1]
    · refine ⟨(if k = 2 then (m:ℤ) - 1 else 0) + (if k = 3 then (m:ℤ) - 1 else 0), ?_⟩
      simp [F1.gen, F1.g2]
    · refine ⟨(if k < 3 then 1 else 0) + (if k = 4 ∧ 4 < m then (m:ℤ) - 4 else 0) + (if k = m then (m:ℤ) - 1 else 0), ?_⟩
      simp [F1.gen, F1.g3]
    · refine ⟨(if k < m then 1 else 0) + (if k = m then (m:ℤ) - 2 else 0), ?_⟩
      simp [F1.gen, F1.phi]

end ExactGames.Skel

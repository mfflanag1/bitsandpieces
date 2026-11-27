import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L63: `cyc_onGraph`

Group: cycle. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L63_cyc_onGraph.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `M_(G,q)` is a market with sector graph `G`: nonnegative, and zero off the cycle edges (paper l. 750–752).

**Proof hint.** Support: if `∑ k ite ≠ 0` some summand is nonzero (`Finset.exists_ne_zero_of_sum_ne_zero`), so `u = c k`, `v = c (finRotate _ k)`, and `hadj k`. Nonnegativity: `Finset.sum_nonneg`; `cycE ≥ 0` because `triA, triB, triC ≥ 0` and `Dcol ≥ 0` (cases on labels, `simp [cycE, triA, triB, triC, Dcol]`, `split_ifs`, `norm_num`). -/
theorem cyc_onGraph {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} {G : SimpleGraph V}
    (hadj : ∀ k, G.Adj (c k) (c (finRotate (n + 3) k))) : (Mcyc q n c).OnGraph G := by
  classical
  have tA : ∀ i j : Lab q, (0 : ℚ) ≤ triA i j := by
    intro i j
    rcases i with s | k | k <;> rcases j with s' | k' | k' <;> simp only [triA] <;> (try split_ifs) <;> norm_num
  have tB : ∀ i j : Lab q, (0 : ℚ) ≤ triB i j := by
    intro i j
    rcases i with s | k | k <;> rcases j with s' | k' | k' <;> simp only [triB] <;> (try split_ifs) <;> norm_num
  have tC : ∀ i j : Lab q, (0 : ℚ) ≤ triC i j := by
    intro i j
    rcases i with s | k | k <;> rcases j with s' | k' | k' <;> simp only [triC] <;> (try split_ifs) <;> norm_num
  have tD : ∀ j : Lab q, (0 : ℝ) ≤ Dcol j := by
    intro j
    rcases j with s | k | k <;> simp only [Dcol] <;> (try split_ifs) <;> norm_num
  have hE : ∀ (k : Fin (n + 3)) (i j : Lab q), 0 ≤ cycE q n k i j := by
    intro k i j
    unfold cycE
    split_ifs <;> first
      | exact_mod_cast tA i j
      | exact_mod_cast tC i j
      | exact_mod_cast tB j i
      | exact tD i
      | exact le_refl _
  refine ⟨fun u v i j hne => ?_, fun u v i j => ?_⟩
  · by_contra hnadj
    apply hne
    show (∑ k : Fin (n + 3), if u = c k ∧ v = c (finRotate (n + 3) k) then cycE q n k i j else 0) = 0
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hnadj (hadj k)
  · show 0 ≤ ∑ k : Fin (n + 3), if u = c k ∧ v = c (finRotate (n + 3) k) then cycE q n k i j else 0
    exact Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact hE k i j
      · exact le_refl _

end TriMarket.Gaps

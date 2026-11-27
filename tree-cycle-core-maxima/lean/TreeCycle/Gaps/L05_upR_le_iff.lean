import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L05: `upR_le_iff`

Group: realgen. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L05_upR_le_iff.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The `k`-th entry of the sorted vector is `≤ s` iff more than `k` entries are `≤ s`.

**Proof hint.** Let `c = #{i | f i ≤ s}`. Counting is invariant under the permutation `Tuple.sort f` (as in `LexCore.card_up`: `Finset.card_equiv`), so `#{j | upR f j ≤ s} = c`. Since `upR f` is monotone (`Tuple.monotone_sort`), `{j | upR f j ≤ s}` is downward closed, hence equals `{j | j.val < c}` (compare cards: a down-closed subset of `Fin n` of card `c` is `Finset.univ.filter (·.val < c)`; or argue both directions directly: if `upR f k ≤ s` then all `j ≤ k` are in the set, so `k+1 ≤ c`; if `upR f k > s` then the set is inside `{j | j < k}`, so `c ≤ k`). -/
theorem upR_le_iff {n : ℕ} (f : Fin n → ℝ) (k : Fin n) (s : ℝ) :
    upR f k ≤ s ↔ k.val < #{i | f i ≤ s} := by
  classical
  have hmono : Monotone (upR f) := Tuple.monotone_sort f
  have hc : #{j | upR f j ≤ s} = #{i | f i ≤ s} :=
    Finset.card_equiv (Tuple.sort f) (by simp [upR])
  constructor
  · intro h
    have h1 : Finset.Iic k ⊆ univ.filter fun j => upR f j ≤ s := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rw [mem_filter]
      exact ⟨mem_univ _, le_trans (hmono hj) h⟩
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iic, hc] at h2
    omega
  · intro h
    by_contra hk
    push_neg at hk
    have h1 : univ.filter (fun j => upR f j ≤ s) ⊆ Finset.Iio k := by
      intro j hj
      rw [mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hjk
      push_neg at hjk
      have := hmono hjk
      linarith [hj.2]
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iio, hc] at h2
    omega

end TriMarket.Gaps

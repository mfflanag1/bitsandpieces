import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L12: `lexLtR_up_of_threshold`

Group: realgen. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L12_lexLtR_up_of_threshold.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Threshold lemma on `Fin n` (real copy of `LexCore.lexLt_up_of_threshold`, used for the uniqueness of the leximin point).

**Proof hint.** Copy the proof of `LexCore.lexLt_up_of_threshold` (file `TreeCycle/Leximin.lean`) with `ℚ` replaced by `ℝ`, `up` by `upR`, `LexLt` by `LexLtR`; first prove the real copies of `card_up` (counting is invariant under `Tuple.sort`) as helper lemmas. -/
theorem lexLtR_up_of_threshold {n : ℕ} (x y : Fin n → ℝ) (t : ℝ)
    (hx : ∀ i, x i < t → y i = x i) (hy : ∀ i, y i < t → x i = y i)
    (hc : #{i | x i ≤ t} < #{i | y i ≤ t}) : LexLtR (upR y) (upR x) := by
  classical
  have l12_card : ∀ (f : Fin n → ℝ) (s : ℝ), #{j | upR f j ≤ s} = #{i | f i ≤ s} :=
    fun f s => Finset.card_equiv (Tuple.sort f) (by simp [upR])
  set a := upR x with ha
  set b := upR y with hb
  have hma : Monotone a := Tuple.monotone_sort x
  have hmb : Monotone b := Tuple.monotone_sort y
  have cnta : ∀ s, #{j | a j ≤ s} = #{i | x i ≤ s} := fun s => l12_card x s
  have cntb : ∀ s, #{j | b j ≤ s} = #{i | y i ≤ s} := fun s => l12_card y s
  have hD : (univ.filter fun k => a k ≠ b k).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hab : a = b := funext fun k => by simpa using hne (mem_univ k)
    have := cnta t
    rw [hab, cntb t] at this
    omega
  set k := (univ.filter fun k => a k ≠ b k).min' hD with hk
  have hkmem : a k ≠ b k := by
    have := (univ.filter fun k => a k ≠ b k).min'_mem hD
    simpa [← hk] using this
  have hbefore : ∀ j, j < k → b j = a j := by
    intro j hj
    by_contra hne
    have : k ≤ j := (univ.filter fun k => a k ≠ b k).min'_le j (by simp [Ne.symm hne])
    exact absurd hj (not_lt.mpr this)
  refine ⟨k, hbefore, ?_⟩
  rcases lt_or_gt_of_ne hkmem with hlt | hlt
  · exfalso
    set s := a k with hs
    have hsub1 : (univ.filter fun j => b j ≤ s) ⊆ univ.filter fun j => j < k := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hjk
      have := hmb (not_lt.mp hjk)
      linarith
    have hsub2 : (univ.filter fun j => j ≤ k) ⊆ univ.filter fun j => a j ≤ s := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hma hj
    have hss : (univ.filter fun j : Fin n => j < k) ⊂ univ.filter fun j => j ≤ k := by
      refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.mpr ⟨k, by simp, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.le
    have hlt' : #{j | b j ≤ s} < #{j | a j ≤ s} :=
      lt_of_le_of_lt (card_le_card hsub1)
        (lt_of_lt_of_le (card_lt_card hss) (card_le_card hsub2))
    rcases lt_or_ge s t with hst | hts
    · have heq : (univ.filter fun i => x i ≤ s) = univ.filter fun i => y i ≤ s := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; have := hx i (lt_of_le_of_lt h hst); linarith
        · intro h; have := hy i (lt_of_le_of_lt h hst); linarith
      rw [cnta s, cntb s, heq] at hlt'
      exact lt_irrefl _ hlt'
    · have hsub3 : (univ.filter fun j => b j ≤ t) ⊆ univ.filter fun j => a j ≤ t := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        have hjk : j < k := by
          by_contra hjk
          have := hmb (not_lt.mp hjk)
          linarith
        rw [← hbefore j hjk]; exact hj
      have := card_le_card hsub3
      rw [cnta t, cntb t] at this
      omega
  · exact hlt

end TriMarket.Gaps

import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L23_tri_core_diagR
import TreeCycle.Gaps.L24_tri_weak_equalR
import TreeCycle.Gaps.L25_tri_stepR

/-!
# Gaps lemma L26: `tri_unmatchedR`

Group: realtri. Difficulty guess: medium. Uses: `mem_coreR_iff` (L21_mem_coreR_iff), `tri_core_diagR` (L23_tri_core_diagR), `tri_weak_equalR` (L24_tri_weak_equalR), `tri_stepR` (L25_tri_stepR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L26_tri_unmatchedR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Lemma `lem:partial`(i) for `P_q` over `ℝ`: `p(U_q) ≤ η = 1` (real copy of `tri_unmatched`).

**Proof hint.** Copy the proof of `tri_unmatched` (L16) with the `R` lemmas and `sumUR`; nonnegativity from `mem_coreR_iff`. -/
theorem tri_unmatchedR {q : ℕ} {p : Player (Lab q) → ℝ} (hp : p ∈ (Mq q).coreR) :
    sumUR q p ≤ 1 := by
  have hdiag := tri_core_diagR hp
  have hw := tri_weak_equalR hp
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ s, f s =
      if h : s ≤ q then p (2, Lab.L ⟨s, Nat.lt_succ_of_le h⟩) else 0 := ⟨_, fun s => rfl⟩
  have hstep : ∀ k : Fin q,
      p (0, Lab.L 0) + p (2, Lab.R k) + p (1, Lab.O k) ≤ f (k.val + 1) - f k.val := by
    intro k
    have hs := (tri_stepR hp k).2
    have hs1 := (tri_stepR hp k).1
    have e1 : f (k.val + 1) = p (2, Lab.L k.succ) := by
      have hk := k.isLt
      rw [hf, dif_pos (by omega)]
      rfl
    have e0 : f k.val = p (2, Lab.L k.castSucc) := by
      have hk := k.isLt
      rw [hf, dif_pos (by omega)]
      rfl
    rw [e1, e0]
    linarith
  have hsum_le : ∑ k : Fin q, (p (0, Lab.L 0) + p (2, Lab.R k) + p (1, Lab.O k))
      ≤ ∑ k : Fin q, (f (k.val + 1) - f k.val) :=
    Finset.sum_le_sum (fun k _ => hstep k)
  have htel : ∑ k : Fin q, (f (k.val + 1) - f k.val) = f q - f 0 := by
    have h := Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) q
    exact h.trans (Finset.sum_range_sub (fun i => f i) q)
  have hfq : f q = p (2, Lab.L (Fin.last q)) := by
    rw [hf, dif_pos (le_refl q)]
    rfl
  have hf0 : f 0 = p (2, Lab.L 0) := by
    rw [hf, dif_pos (Nat.zero_le q)]
    rfl
  have hR : ∑ k : Fin q, (p (0, Lab.R k) + p (1, Lab.O k) + p (2, Lab.R k))
      = ∑ k : Fin q, (p (0, Lab.L 0) + p (2, Lab.R k) + p (1, Lab.O k)) :=
    Finset.sum_congr rfl (fun k _ => by rw [hw.2 k]; ring)
  have hd := hdiag.1 (Fin.last q)
  unfold sumUR
  linarith

end TriMarket.Gaps

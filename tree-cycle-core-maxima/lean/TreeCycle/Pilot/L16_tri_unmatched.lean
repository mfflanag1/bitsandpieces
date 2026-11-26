import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L13_tri_core_diag
import TreeCycle.Pilot.L14_tri_weak_equal
import TreeCycle.Pilot.L15_tri_step

/-!
# Pilot lemma L16: `tri_unmatched`

Group: triangle. Difficulty guess: hard. Uses: `tri_core_diag` (L13_tri_core_diag), `tri_weak_equal` (L14_tri_weak_equal), `tri_step` (L15_tri_step).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L16_tri_unmatched.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:partial`(i) for the matching `P_q`: the players `U_q` of (`eq:unmatched`) receive at most the shortfall `η = 1`.

**Proof hint.** Direct proof (no matchings needed). Write `α = p(0,L 0)`, `l_s = p(2, L s)`. By
`tri_core_diag` at `L_q`: `p(0,L_q) + p(1,L_q) = 1 - l_q`; by `tri_weak_equal` `p(0,R k) = α`.
So `sumU q p = 1 + l_0 - l_q + Σ_k (α + p(1,O k) + p(2,R k))`. By `tri_step`,
`l_(k+1) - l_k ≥ α + r_k + d_k + o_k - l_k ≥ α + r_k + d_k`. Telescope: prove by induction on
`m ≤ q` that `Σ_(k<m) (α + d_k + r_k) ≤ l_m - l_0`, using
`g : ℕ → ℚ := fun s => if h : s ≤ q then p (2, Lab.L ⟨s, by omega⟩) else 0` and
`Fin.sum_univ_eq_sum_range`, `Finset.sum_range_succ`. Conclude with `linarith`. -/
theorem tri_unmatched {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) : sumU q p ≤ 1 := by
  have hdiag := tri_core_diag hp
  have hw := tri_weak_equal hp
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, ∀ s, f s =
      if h : s ≤ q then p (2, Lab.L ⟨s, Nat.lt_succ_of_le h⟩) else 0 := ⟨_, fun s => rfl⟩
  have hstep : ∀ k : Fin q,
      p (0, Lab.L 0) + p (2, Lab.R k) + p (1, Lab.O k) ≤ f (k.val + 1) - f k.val := by
    intro k
    have hs := (tri_step hp k).2
    have hs1 := (tri_step hp k).1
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
  unfold sumU
  linarith

end TriMarket.Pilot

import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L53: `cycle_of_not_acyclic`

Group: cycle. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L53_cycle_of_not_acyclic.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A graph that contains a cycle has a simple cycle `c 0, …, c (n+2)` (`ℓ = n + 3 ≥ 3`), listed in cyclic order (paper l. 735–737).

**Proof hint.** `unfold SimpleGraph.IsAcyclic at hG; push_neg at hG` gives `v` and `w : G.Walk v v` with `w.IsCycle`. `ℓ := w.length ≥ 3` (`SimpleGraph.Walk.IsCycle.three_le_length`); write `ℓ = n + 3`. Let `c k := w.getVert k.val`. Injective: `SimpleGraph.Walk.IsCycle.getVert_injOn'` (indices `≤ ℓ - 1`). Adjacency: for `k.val + 1 < ℓ`, `SimpleGraph.Walk.adj_getVert_succ`; `finRotate_apply`/`Fin.val_add` give `(finRotate _ k).val = k.val + 1`. For `k.val = ℓ - 1`, `finRotate` gives `0`, and `w.getVert ℓ = v = w.getVert 0` (`getVert_length`, `getVert_zero`), so `adj_getVert_succ` at `ℓ - 1` applies. -/
theorem cycle_of_not_acyclic {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) :
    ∃ n, ∃ c : Fin (n + 3) → V, Function.Injective c ∧
      ∀ k, G.Adj (c k) (c (finRotate (n + 3) k)) := by
  unfold SimpleGraph.IsAcyclic at hG
  push_neg at hG
  obtain ⟨v, w, hw⟩ := hG
  have h3 := hw.three_le_length
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 3 := ⟨w.length - 3, by omega⟩
  have hv : w.getVert (n + 3) = v := by
    have := w.getVert_length
    rw [hn] at this
    exact this
  refine ⟨n, fun k => w.getVert k.val, ?_, ?_⟩
  · intro k1 k2 h
    have h' : w.getVert k1.val = w.getVert k2.val := h
    apply Fin.ext
    have hk1 : k1.val ∈ {i : ℕ | i ≤ w.length - 1} := by
      have := k1.isLt
      simp only [Set.mem_setOf_eq]
      omega
    have hk2 : k2.val ∈ {i : ℕ | i ≤ w.length - 1} := by
      have := k2.isLt
      simp only [Set.mem_setOf_eq]
      omega
    exact hw.getVert_injOn' hk1 hk2 h'
  · intro k
    show G.Adj (w.getVert k.val) (w.getVert (finRotate (n + 3) k).val)
    by_cases hl : k = Fin.last (n + 2)
    · have hz : (finRotate (n + 3) k).val = 0 := by
        rw [coe_finRotate, if_pos hl]
      have hk : k.val = n + 2 := by
        rw [hl]
        simp
      have hadj := w.adj_getVert_succ (i := n + 2) (by omega)
      rw [show n + 2 + 1 = n + 3 from rfl, hv] at hadj
      rw [hz, w.getVert_zero, hk]
      exact hadj
    · have hne : k.val ≠ n + 2 := fun e => hl (Fin.ext (by simpa using e))
      have hk' : (finRotate (n + 3) k).val = k.val + 1 := by
        rw [coe_finRotate, if_neg hl]
      rw [hk']
      have hlt : k.val < w.length := by
        have := k.isLt
        rw [hn]
        omega
      exact w.adj_getVert_succ hlt

end TriMarket.Gaps

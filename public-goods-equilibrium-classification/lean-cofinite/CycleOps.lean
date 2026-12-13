import PinCycle
import Girth

namespace CofiniteGoods
open Function
open scoped Classical BigOperators

theorem ringNext_eq_mod {n : ℕ} (i : Fin n) :
    (ringNext i).val = (i.val+1)%n := by
  have hi := i.isLt
  by_cases hz : i.val+1=n
  · simp [ringNext,hz]
  · simp [ringNext,hz,Nat.mod_eq_of_lt (show i.val+1<n by omega)]

theorem ringNext_iterate_mod {n : ℕ} (i : Fin n) (k : ℕ) :
    (ringNext^[k] i).val = (i.val+k)%n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih => rw [Function.iterate_succ_apply',ringNext_eq_mod,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem ringNext_reaches {n : ℕ} (i j : Fin n) : ∃ k, ringNext^[k] i = j := by
  have hi := i.isLt
  by_cases h : i.val≤j.val
  · refine ⟨j.val-i.val,Fin.ext ?_⟩
    rw [ringNext_iterate_mod,Nat.add_sub_of_le h,Nat.mod_eq_of_lt j.isLt]
  · refine ⟨n+j.val-i.val,Fin.ext ?_⟩
    have hh : i.val≤n+j.val := by omega
    rw [ringNext_iterate_mod,Nat.add_sub_of_le hh,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]

theorem cycle_next_edge {V : Type*} {G : SimpleGraph V} {n : ℕ} (C : SimpleCycle G n) (i : Fin n) :
    G.Adj (C.vertex i) (C.vertex (ringNext i)) := by
  have hi := i.isLt
  by_cases hz : i.val+1=n
  · have he : i = ⟨n-1,by omega⟩ := Fin.ext (by dsimp; omega)
    have hN : ringNext i = ⟨0,by omega⟩ := Fin.ext (by simp [ringNext,hz])
    rw [hN]
    change G.Adj (C.vertex i) (C.vertex ⟨0,lt_of_lt_of_le (by decide : 0<3) C.length_ge⟩)
    rw [he]
    exact C.closing
  · have hh : i.val+1<n := by omega
    have hN : ringNext i = ⟨i.val+1,hh⟩ := Fin.ext (by simp [ringNext,hz])
    rw [hN]
    exact C.consecutive i.val hh

theorem cycle_prev_edge {V : Type*} {G : SimpleGraph V} {n : ℕ} (C : SimpleCycle G n) (i : Fin n) :
    G.Adj (C.vertex i) (C.vertex (ringPrev i)) := by
  have h := cycle_next_edge C (ringPrev i)
  rw [ringNext_prev] at h
  exact G.symm h

theorem no_cross_if_single_edge {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (C : SimpleCycle G n) (p : V → Prop) (a b : V)
    (hCut : ∀ u v, p u → ¬p v → G.Adj u v → u=a ∧ v=b) :
    ∀ i j, p (C.vertex i) ↔ p (C.vertex j) := by
  have hStep (i : Fin n) : p (C.vertex i) → p (C.vertex (ringNext i)) := by
    intro hP
    by_contra hn
    have hForward := hCut _ _ hP hn (cycle_next_edge C i)
    have hOpp : ∃ j, ¬p (C.vertex j) ∧ p (C.vertex (ringNext j)) := by
      by_contra hNo
      push Not at hNo
      have hp (k : ℕ) : ¬p (C.vertex (ringNext^[k] (ringNext i))) := by
        induction k with
        | zero => exact hn
        | succ k ih => rw [Function.iterate_succ_apply']; exact hNo _ ih
      obtain ⟨k,hk⟩ := ringNext_reaches (ringNext i) i
      exact (hk ▸ hp k) hP
    obtain ⟨j,hj,hNj⟩ := hOpp
    have hBackward := hCut _ _ hNj hj (G.symm (cycle_next_edge C j))
    have h1 : i=ringNext j := C.oneToOne (hForward.1.trans hBackward.1.symm)
    have h2 : ringNext i=j := C.oneToOne (hForward.2.trans hBackward.2.symm)
    have h3 : ringPrev i = j := by rw [h1,ringPrev_next]
    exact ring_neighbors_ne C.length_ge i (h2.trans h3.symm)
  have hReach (i j : Fin n) (hi : p (C.vertex i)) : p (C.vertex j) := by
    obtain ⟨k,hk⟩ := ringNext_reaches i j
    have hIt (l : ℕ) : p (C.vertex (ringNext^[l] i)) := by
      induction l with
      | zero => exact hi
      | succ l ih => rw [Function.iterate_succ_apply']; exact hStep _ ih
    exact hk ▸ hIt k
  intro i j
  exact ⟨hReach i j,hReach j i⟩

theorem cycle_cannot_contain_leaf {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (C : SimpleCycle G n) (v w : V) (h : ∀ u, G.Adj v u → u=w) (i : Fin n) :
    C.vertex i ≠ v := by
  intro hi
  have h1 := cycle_next_edge C i
  have h2 := cycle_prev_edge C i
  rw [hi] at h1 h2
  exact ring_neighbors_ne C.length_ge i (C.oneToOne ((h _ h1).trans (h _ h2).symm))

end CofiniteGoods
#print axioms CofiniteGoods.no_cross_if_single_edge
#print axioms CofiniteGoods.cycle_cannot_contain_leaf

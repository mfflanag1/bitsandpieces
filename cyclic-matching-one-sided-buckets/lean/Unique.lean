import Matching

namespace CyclicBuckets
open Function

theorem iterate_next_mod {d : ℕ} (s : Fin (d+1)) (k : ℕ) :
    (nextSide^[k] s).val = (s.val+k)%(d+1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt s.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((nextSide^[k] s).val+1)%(d+1) = (s.val+(k+1))%(d+1)
    rw [ih,Nat.mod_add_mod,Nat.add_assoc]

theorem next_iterate_reaches {d : ℕ} (s j : Fin (d+1)) :
    ∃ k, nextSide^[k] s = j := by
  by_cases h : s.val ≤ j.val
  · refine ⟨j.val-s.val,Fin.ext ?_⟩
    rw [iterate_next_mod,Nat.add_sub_of_le h,Nat.mod_eq_of_lt j.isLt]
  · refine ⟨d+1+j.val-s.val,Fin.ext ?_⟩
    have hh : s.val ≤ d+1+j.val := by omega
    rw [iterate_next_mod,Nat.add_sub_of_le hh,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]

theorem assigned_tuple_unique {d : ℕ} {Agent : Type*}
    (partner : Fin (d+1) → Agent → Agent)
    (v w : Fin (d+1) → Agent)
    (hv : ∀ j, partner j (v j) = v (nextSide j))
    (hw : ∀ j, partner j (w j) = w (nextSide j))
    (s : Fin (d+1)) (h : v s = w s) : v = w := by
  have he (k : ℕ) : v (nextSide^[k] s) = w (nextSide^[k] s) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply',←hv,←hw,ih]
  funext j
  obtain ⟨k,hk⟩ := next_iterate_reaches s j
  rw [←hk]
  exact he k

theorem exists_stable_cyclic_partition {d : ℕ} {Agent : Type*} [Fintype Agent] [DecidableEq Agent]
    (hd : 1 ≤ d) (rank : Fin (d+1) → Agent → Agent → ℕ) (bucket : Agent → ℕ)
    (priority : ∀ a b c, bucket b < bucket c → rank (Fin.last d) a b < rank (Fin.last d) a c)
    (width : ∀ b, (Finset.univ.filter (fun a => bucket a = b)).card ≤ d+1) :
    ∃ P : PeelPlan rank (fun _ => Finset.univ),
      WeaklyStable (P.toMarket rank bucket) ∧
      ∀ s a, ∃! v : Fin (d+1) → Agent, v s = a ∧
        ∀ j, P.partner j (v j) = v (nextSide j) := by
  obtain ⟨P,hP,hV⟩ := exists_weakly_stable_cyclic_matching hd rank bucket priority width
  refine ⟨P,hP,?_⟩
  intro s a
  obtain ⟨v,hv,hArc⟩ := hV s a
  exact ⟨v,⟨hv,hArc⟩,fun w ⟨hw,hArc'⟩ =>
    assigned_tuple_unique P.partner w v hArc' hArc s (hw.trans hv.symm)⟩

end CyclicBuckets

#print axioms CyclicBuckets.assigned_tuple_unique
#print axioms CyclicBuckets.exists_stable_cyclic_partition

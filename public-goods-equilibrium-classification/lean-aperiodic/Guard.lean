import Weighted

namespace CofiniteGoods
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

def guardAdj (G : SimpleGraph V) (v u : V × Fin 3) : Prop :=
  match v.2, u.2 with
  | 0, 0 => G.Adj v.1 u.1
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => v.1 = u.1
  | 2, 2 => v.1 ≠ u.1
  | _, _ => False

def guardGraph (G : SimpleGraph V) : SimpleGraph (V × Fin 3) where
  Adj := guardAdj G
  symm := by
    rintro ⟨v,i⟩ ⟨u,j⟩ h
    fin_cases i <;> fin_cases j <;> simp [guardAdj] at h ⊢
    · exact G.symm h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact Ne.symm h
  loopless := by
    rintro ⟨v,i⟩
    fin_cases i <;> simp [guardAdj,G.loopless]

def guardWeights (a s H : ℕ) (v : V × Fin 3) : ℕ := ![a,s,H] v.2

noncomputable def otherGuards (x : V × Fin 3 → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun u => v ≠ u ∧ x (u,2) = true)).card

def bonus (b : Bool) (n : ℕ) : ℕ := if b then n else 0

theorem weighted_as_sum (G : SimpleGraph V) (w : V → ℕ) (x : V → Bool) (v : V) :
    weightedCount G w x v = ∑ u, if G.Adj v u ∧ x u = true then w u else 0 := by
  classical
  simp [weightedCount,activeNeighbors,Finset.sum_filter]

theorem filtered_singleton_card (v : V) (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun u => v = u ∧ p u)).card = (if p v then 1 else 0) := by
  classical
  have hf : Finset.univ.filter (fun u => v = u ∧ p u) = ({v} : Finset V).filter p := by
    ext u
    simp [eq_comm]
  rw [hf]
  by_cases hp : p v <;> simp [Finset.filter_singleton,hp]

theorem single_bonus (v : V) (xs : V → Bool) (m : ℕ) :
    (Finset.univ.filter (fun u => v = u ∧ xs u = true)).card * m = bonus (xs v) m := by
  rw [filtered_singleton_card]
  by_cases h : xs v = true <;> simp [h,bonus]

theorem guard_data_count (G : SimpleGraph V) (x : V × Fin 3 → Bool) (a s H : ℕ) (v : V) :
    weightedCount (guardGraph G) (guardWeights a s H) x (v,0) =
      a * count G (fun u => x (u,0)) v + bonus (x (v,1)) s := by
  classical
  rw [weighted_as_sum,←Finset.univ_product_univ,Finset.sum_product]
  simp only [Fin.sum_univ_three,guardGraph,guardAdj,guardWeights,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,false_and,ite_false,add_zero,Finset.sum_add_distrib]
  rw [←Finset.sum_filter,←Finset.sum_filter]
  simp [count,activeNeighbors,Nat.mul_comm]
  exact (Nat.mul_comm _ _).trans (single_bonus v (fun u => x (u,1)) s)

theorem guard_representative_count (G : SimpleGraph V) (x : V × Fin 3 → Bool) (a s H : ℕ) (v : V) :
    weightedCount (guardGraph G) (guardWeights a s H) x (v,1) =
      bonus (x (v,0)) a + bonus (x (v,2)) H := by
  classical
  rw [weighted_as_sum,←Finset.univ_product_univ,Finset.sum_product]
  simp only [Fin.sum_univ_three,guardGraph,guardAdj,guardWeights,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,false_and,ite_false,add_zero,Finset.sum_add_distrib]
  rw [←Finset.sum_filter,←Finset.sum_filter]
  simp only [Finset.sum_const,smul_eq_mul,single_bonus]
  rfl

theorem guard_guard_count (G : SimpleGraph V) (x : V × Fin 3 → Bool) (a s H : ℕ) (v : V) :
    weightedCount (guardGraph G) (guardWeights a s H) x (v,2) =
      bonus (x (v,1)) s + H * otherGuards x v := by
  classical
  rw [weighted_as_sum,←Finset.univ_product_univ,Finset.sum_product]
  simp only [Fin.sum_univ_three,guardGraph,guardAdj,guardWeights,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,false_and,ite_false,zero_add,Finset.sum_add_distrib]
  rw [←Finset.sum_filter,←Finset.sum_filter]
  simp [otherGuards,Nat.mul_comm]
  exact (Nat.mul_comm _ _).trans (single_bonus v (fun u => x (u,1)) s)

end CofiniteGoods
#print axioms CofiniteGoods.guard_data_count
#print axioms CofiniteGoods.guard_representative_count
#print axioms CofiniteGoods.guard_guard_count

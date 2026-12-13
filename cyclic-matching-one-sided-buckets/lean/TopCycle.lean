import Elimination
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq

open Function
namespace CyclicBuckets
noncomputable section

def nextSide {d : ℕ} (s : Fin (d+1)) : Fin (d+1) :=
  ⟨(s.val+1)%(d+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

abbrev ResidualVertex {d : ℕ} {Agent : Type*} (active : Fin (d+1) → Finset Agent) :=
  {x : Fin (d+1) × Agent // x.2 ∈ active x.1}

variable {d : ℕ} {Agent : Type*} [Fintype Agent] [DecidableEq Agent]

def bestSuccessor (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) (h : ∀ s,(active s).Nonempty)
    (x : ResidualVertex active) : ResidualVertex active :=
  ⟨(nextSide x.val.1,(Finset.exists_min_image _ (rank x.val.1 x.val.2) (h _)).choose),
    (Finset.exists_min_image _ (rank x.val.1 x.val.2) (h _)).choose_spec.1⟩

omit [Fintype Agent] [DecidableEq Agent] in
theorem bestSuccessor_next_side (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) (h : ∀ s,(active s).Nonempty) (x : ResidualVertex active) :
    (bestSuccessor rank active h x).val.1 = nextSide x.val.1 := rfl

omit [Fintype Agent] [DecidableEq Agent] in
theorem bestSuccessor_minimal (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) (h : ∀ s,(active s).Nonempty)
    (x : ResidualVertex active) (y : Agent) (hy : y ∈ active (nextSide x.val.1)) :
    rank x.val.1 x.val.2 (bestSuccessor rank active h x).val.2 ≤ rank x.val.1 x.val.2 y :=
  (Finset.exists_min_image _ (rank x.val.1 x.val.2) (h _)).choose_spec.2 y hy

omit [Fintype Agent] [DecidableEq Agent] in
theorem phase_iterate (act : Fin (d+1) → Finset Agent)
    (f : ResidualVertex act → ResidualVertex act)
    (hf : ∀ x, (f x).val.1 = nextSide x.val.1) (x : ResidualVertex act) (k : ℕ) :
    ((f^[k]) x).val.1.val = (x.val.1.val+k)%(d+1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.val.1.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply',hf]
    change ((((f^[k]) x).val.1.val)+1)%(d+1) = _
    rw [ih,Nat.mod_add_mod]
    rfl

omit [Fintype Agent] [DecidableEq Agent] in
theorem periodic_side_multiple (act : Fin (d+1) → Finset Agent)
    (f : ResidualVertex act → ResidualVertex act)
    (hf : ∀ x, (f x).val.1 = nextSide x.val.1) (x : ResidualVertex act) (k : ℕ)
    (h : Function.IsPeriodicPt f k x) : d+1 ∣ k := by
  have hh := phase_iterate act f hf x k
  rw [show (f^[k]) x = x from h] at hh
  have hh' : x.val.1.val ≡ x.val.1.val+k [MOD d+1] := by
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt x.val.1.isLt]
  have hi := Nat.modEq_iff_dvd.mp hh'
  have hi' : ((d:ℤ)+1) ∣ (k:ℤ) := by simpa using hi
  exact_mod_cast hi'

theorem finite_map_has_positive_period {A : Type*} [Finite A] (f : A → A) (a : A) :
    ∃ x : A, ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt f k x := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (f^[n]) a)
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨(f^[i]) a,j-i,by omega,?_⟩
    change (f^[j-i]) ((f^[i]) a) = (f^[i]) a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, he]
  · refine ⟨(f^[j]) a,i-j,by omega,?_⟩
    change (f^[i-j]) ((f^[j]) a) = (f^[j]) a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, he]

omit [DecidableEq Agent] in
/-- Every nonempty residual side admits an actual directed top-choice cycle,
with length a positive multiple of the number of sides and no repeated
vertex before closure. This is one sublemma of the peel construction. -/
theorem residual_top_cycle (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) (h : ∀ s,(active s).Nonempty) :
    let f := bestSuccessor rank active h
    ∃ x : ResidualVertex active, ∃ k : ℕ, 0 < k ∧ d+1 ∣ k ∧
      Function.IsPeriodicPt f k x ∧
      Function.Injective (fun i : Fin k => (f^[i.val]) x) := by
  let f := bestSuccessor rank active h
  let start : ResidualVertex active := ⟨(First d,(h (First d)).choose),(h (First d)).choose_spec⟩
  obtain ⟨x,p,hp,hP⟩ := finite_map_has_positive_period f start
  let k := Function.minimalPeriod f x
  have hk : 0 < k := hP.minimalPeriod_pos hp
  have hkP : Function.IsPeriodicPt f k x := Function.isPeriodicPt_minimalPeriod _ _
  refine ⟨x,k,hk,periodic_side_multiple active f (bestSuccessor_next_side rank active h) x k hkP,hkP,?_⟩
  intro i j hij
  apply Fin.ext
  exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.mpr i.isLt) (Set.mem_Iio.mpr j.isLt) hij

end
end CyclicBuckets

#print axioms CyclicBuckets.bestSuccessor_minimal
#print axioms CyclicBuckets.periodic_side_multiple
#print axioms CyclicBuckets.residual_top_cycle

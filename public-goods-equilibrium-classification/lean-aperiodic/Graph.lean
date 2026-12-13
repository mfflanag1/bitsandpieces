import Mathlib.Tactic

namespace CofiniteGoods

/-- Simple undirected graph on a finite vertex type when used below. -/
structure SimpleGraph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ ⦃v w⦄, Adj v w → Adj w v
  loopless : ∀ v, ¬ Adj v v

variable {V : Type*} [Fintype V]

noncomputable def activeNeighbors (G : SimpleGraph V) (x : V → Bool) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => G.Adj v w ∧ x w = true)

noncomputable def count (G : SimpleGraph V) (x : V → Bool) (v : V) : ℕ :=
  (activeNeighbors G x v).card

def Equilibrium (G : SimpleGraph V) (T : ℕ → Bool) (x : V → Bool) : Prop :=
  ∀ v, x v = T (count G x v)

def Nontrivial (x : V → Bool) : Prop := ∃ v, x v = true

theorem identical_neighbor_actions {G : SimpleGraph V} {T : ℕ → Bool} {x : V → Bool}
    (h : Equilibrium G T x) {v w : V} (hn : ∀ z, G.Adj v z ↔ G.Adj w z) : x v = x w := by
  have hset : activeNeighbors G x v = activeNeighbors G x w := by
    ext z
    simp only [activeNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hn z]
  rw [h v,h w,count,count,hset]

def basePattern (k : ℕ) : Bool := decide (k ≠ 1)

theorem last_zero_scaling (T : ℕ → Bool) (a : ℕ) (ha : 0 < a)
    (h0 : T 0 = true) (hzero : T a = false) (ht : ∀ b > a, T b = true) (k : ℕ) :
    T (a*k) = basePattern k := by
  cases k with
  | zero => simpa [basePattern] using h0
  | succ k =>
    cases k with
    | zero => simpa [basePattern] using hzero
    | succ k =>
      rw [ht (a*(k+2)) (by nlinarith)]
      simp [basePattern]

end CofiniteGoods

#print axioms CofiniteGoods.identical_neighbor_actions
#print axioms CofiniteGoods.last_zero_scaling

import Gadgets

namespace CofiniteGoods
variable {V : Type*} [Fintype V]

theorem count_pos_iff (G : SimpleGraph V) (x : V → Bool) (v : V) :
    0 < count G x v ↔ ∃ u, G.Adj v u ∧ x u = true := by
  classical
  rw [count,Finset.card_pos]
  simp [Finset.Nonempty,activeNeighbors]

theorem equality_local (T : ℕ → Bool) (hT : PrefixOK T) (x : Bool) (n : ℕ) (hn : n ≤ 2) :
    x = T (1+n) ↔ (x = true ↔ 0 < n) := by
  interval_cases n <;> cases x <;>
    simp [hT 1 (by decide),hT 2 (by decide),hT 3 (by decide),basePattern]

/-- Each vertex has one external active neighbor in addition to its
neighbors in G. Any number of external inactive neighbors is irrelevant. -/
def EqualityEquations (G : SimpleGraph V) (T : ℕ → Bool) (x : V → Bool) : Prop :=
  ∀ v, x v = T (1+count G x v)

theorem equality_adjacent (G : SimpleGraph V) (T : ℕ → Bool) (hT : PrefixOK T)
    (x : V → Bool) (h : EqualityEquations G T x) (hd : ∀ v, count G x v ≤ 2)
    {v u : V} (hedge : G.Adj v u) : x v = x u := by
  have huv (p q : V) (hpq : G.Adj p q) (hq : x q = true) : x p = true :=
    (equality_local T hT (x p) (count G x p) (hd p)).mp (h p) |>.mpr
      ((count_pos_iff G x p).mpr ⟨q,hpq,hq⟩)
  cases hv : x v <;> cases hu : x u
  · rfl
  · rw [huv v u hedge hu] at hv
    contradiction
  · rw [huv u v (G.symm hedge) hv] at hu
    contradiction
  · rfl

theorem equality_connected_iff (G : SimpleGraph V) (T : ℕ → Bool) (hT : PrefixOK T)
    (x : V → Bool) (hd : ∀ v, count G x v ≤ 2) (hne : ∀ v, ∃ u, G.Adj v u)
    (hc : ∀ v u, Relation.ReflTransGen G.Adj v u) :
    EqualityEquations G T x ↔ ∀ v u, x v = x u := by
  constructor
  · intro h v u
    induction hc v u with
    | refl => rfl
    | tail _ hEdge ih => exact ih.trans (equality_adjacent G T hT x h hd hEdge)
  · intro hx v
    apply (equality_local T hT _ _ (hd v)).mpr
    constructor
    · intro hv
      obtain ⟨u,hu⟩ := hne v
      exact (count_pos_iff G x v).mpr ⟨u,hu,(hx u v).trans hv⟩
    · intro hn
      obtain ⟨u,_,hu⟩ := (count_pos_iff G x v).mp hn
      exact (hx v u).trans hu

end CofiniteGoods
#print axioms CofiniteGoods.equality_connected_iff

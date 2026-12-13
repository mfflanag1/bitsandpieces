import Graph

namespace CofiniteGoods
open scoped BigOperators
variable {V : Type*} [Fintype V]

/-- An independent clone block for each vertex, with complete bipartite
edges for each old adjacency. Block sizes are allowed to vary. -/
def variableBlowup (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph (Σ v, Fin (w v)) :=
  ⟨fun v u => G.Adj v.1 u.1, fun _ _ h => G.symm h, fun v => G.loopless v.1⟩

def liftWeighted (w : V → ℕ) (x : V → Bool) : (Σ v, Fin (w v)) → Bool := fun v => x v.1

noncomputable def weightedCount (G : SimpleGraph V) (w : V → ℕ) (x : V → Bool) (v : V) : ℕ :=
  ∑ z ∈ activeNeighbors G x v, w z

def WeightedEq (G : SimpleGraph V) (w : V → ℕ) (T : ℕ → Bool) (x : V → Bool) : Prop :=
  ∀ v, x v = T (weightedCount G w x v)

theorem count_variableBlowup (G : SimpleGraph V) (w : V → ℕ) (x : V → Bool) (v : Σ v, Fin (w v)) :
    count (variableBlowup G w) (liftWeighted w x) v = weightedCount G w x v.1 := by
  classical
  have he : activeNeighbors (variableBlowup G w) (liftWeighted w x) v =
      (activeNeighbors G x v.1).sigma (fun z => (Finset.univ : Finset (Fin (w z)))) := by
    ext z
    simp [activeNeighbors,variableBlowup,liftWeighted]
  rw [count,he,Finset.card_sigma,weightedCount]
  simp

theorem weightedEq_lift_iff (G : SimpleGraph V) (w : V → ℕ) (T : ℕ → Bool)
    (hp : ∀ v, 0 < w v) (x : V → Bool) :
    Equilibrium (variableBlowup G w) T (liftWeighted w x) ↔ WeightedEq G w T x := by
  constructor
  · intro h v
    have he := h ⟨v,⟨0,hp v⟩⟩
    rw [count_variableBlowup] at he
    exact he
  · intro h v
    change x v.1 = T (count (variableBlowup G w) (liftWeighted w x) v)
    rw [count_variableBlowup]
    exact h v.1

omit [Fintype V] in
theorem weightedNontrivial_lift_iff (w : V → ℕ) (hp : ∀ v, 0 < w v) (x : V → Bool) :
    Nontrivial (liftWeighted w x) ↔ Nontrivial x := by
  constructor
  · rintro ⟨⟨v,_⟩,hv⟩
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨v,⟨0,hp v⟩⟩,hv⟩

theorem variableBlowup_correspondence (G : SimpleGraph V) (w : V → ℕ) (T : ℕ → Bool)
    (hp : ∀ v, 0 < w v) :
    (∃ z, Equilibrium (variableBlowup G w) T z ∧ Nontrivial z) ↔
    (∃ x, WeightedEq G w T x ∧ Nontrivial x) := by
  constructor
  · rintro ⟨z,hz,hn⟩
    let x := fun v : V => z ⟨v,⟨0,hp v⟩⟩
    have he : z = liftWeighted w x := by
      funext v
      exact identical_neighbor_actions hz (v := v) (w := ⟨v.1,⟨0,hp v.1⟩⟩) (fun _ => Iff.rfl)
    exact ⟨x,(weightedEq_lift_iff G w T hp x).mp (he ▸ hz),
      (weightedNontrivial_lift_iff w hp x).mp (he ▸ hn)⟩
  · rintro ⟨x,hx,hn⟩
    exact ⟨liftWeighted w x,(weightedEq_lift_iff G w T hp x).mpr hx,
      (weightedNontrivial_lift_iff w hp x).mpr hn⟩

theorem constant_scale (G : SimpleGraph V) (a : ℕ) (x : V → Bool) (v : V) :
    weightedCount G (fun _ => a) x v = a * count G x v := by
  simp [weightedCount,count,Nat.mul_comm]

theorem fixedBlowup_correspondence (G : SimpleGraph V) (T : ℕ → Bool) (a : ℕ) (ha : 0 < a) :
    (∃ x, Equilibrium (variableBlowup G (fun _ => a)) T x ∧ Nontrivial x) ↔
    (∃ x, Equilibrium G (fun k => T (a*k)) x ∧ Nontrivial x) := by
  rw [variableBlowup_correspondence G _ T (fun _ => ha)]
  simp only [WeightedEq,Equilibrium,constant_scale]

theorem last_zero_nontrivial_equivalence (G : SimpleGraph V) (T : ℕ → Bool) (a : ℕ)
    (ha : 0 < a) (h0 : T 0 = true) (hzero : T a = false) (ht : ∀ b > a, T b = true) :
    (∃ x, Equilibrium (variableBlowup G (fun _ => a)) T x ∧ Nontrivial x) ↔
    (∃ x, Equilibrium G basePattern x ∧ Nontrivial x) := by
  rw [fixedBlowup_correspondence G T a ha,funext (last_zero_scaling T a ha h0 hzero ht)]

end CofiniteGoods
#print axioms CofiniteGoods.variableBlowup_correspondence
#print axioms CofiniteGoods.fixedBlowup_correspondence
#print axioms CofiniteGoods.last_zero_nontrivial_equivalence

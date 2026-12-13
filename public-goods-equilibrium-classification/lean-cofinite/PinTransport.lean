import PinCycle

namespace CofiniteGoods
open scoped Classical BigOperators
variable {U P : Type*} [Fintype U] [Fintype P]

noncomputable def pinMultiplicity (owner : P → U) (u : U) : ℕ :=
  (Finset.univ.filter (fun p => owner p=u)).card

def PinAdjustedEq (G : SimpleGraph U) (owner : P → U) (T : ℕ → Bool) (x : U → Bool) : Prop :=
  ∀ u, x u = T (count G x u + pinMultiplicity owner u)

theorem pinAttached_core_count (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (x : U ⊕ (P × PinV n) → Bool) (hRing : ∀ p i, x (ring p i) = true) (u : U) :
    count (pinAttached G owner n hn) x (.inl u) =
      count G (fun v => x (.inl v)) u + pinMultiplicity owner u := by
  classical
  have hc : (∑ v : U, if G.Adj u v ∧ x (.inl v) = true then (1:ℕ) else 0) =
      count G (fun v => x (.inl v)) u := by
    rw [←Finset.sum_filter]
    simp [count,activeNeighbors]
  have hlocal (p : P) : (∑ v : PinV n, if attachAdj G owner n (.inl u) (.inr (p,v)) ∧
      x (.inr (p,v)) = true then (1:ℕ) else 0) = if owner p=u then 1 else 0 := by
    let i0 : Fin n := ⟨0,by omega⟩
    rw [Fintype.sum_sum_type]
    simp only [attachAdj,false_and,ite_false,Finset.sum_const_zero,add_zero]
    have hF (i : Fin n) : x (.inr (p,.inl i)) = true := hRing p i
    simp only [hF,and_true]
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    have he : (Finset.univ.filter (fun i : Fin n => i.val=0 ∧ owner p=u)) =
        (Finset.univ.filter (fun i : Fin n => i0=i ∧ owner p=u)) := by
      ext i
      have hi : i.val=0 ↔ i0=i := ⟨fun h => Fin.ext h.symm,fun h => h.symm ▸ rfl⟩
      simp only [Finset.mem_filter,hi]
    rw [he]
    change (Finset.univ.filter (fun i : Fin n => i0=i ∧ owner p=u)).card = _
    have hf : (Finset.univ.filter (fun i : Fin n => i0=i ∧ owner p=u)) =
        ({i0} : Finset (Fin n)).filter (fun _ => owner p=u) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_singleton,Finset.mem_univ,true_and]
      rw [eq_comm (a := i0)]
    rw [hf,Finset.filter_singleton]
    by_cases hh : owner p=u <;> simp [hh]
  have hRest : (∑ v : P × PinV n, if attachAdj G owner n (.inl u) (.inr v) ∧
      x (.inr v) = true then (1:ℕ) else 0) = pinMultiplicity owner u := by
    rw [←Finset.univ_product_univ,Finset.sum_product]
    simp_rw [hlocal]
    rw [←Finset.sum_filter]
    simp [pinMultiplicity]
  rw [←show weightedCount (pinAttached G owner n hn) (fun _ => 1) x (.inl u) =
       count (pinAttached G owner n hn) x (.inl u) by simp [constant_scale]]
  rw [weighted_as_sum,Fintype.sum_sum_type]
  exact congrArg₂ Nat.add hc hRest

def extendPins {n : ℕ} (x : U → Bool) : U ⊕ (P × PinV n) → Bool
  | .inl u => x u
  | .inr (_,.inl _) => true
  | .inr (_,.inr _) => false

theorem pinAttached_equilibrium_iff (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (T : ℕ → Bool) (hT : PrefixOK T) (x : U → Bool) :
    Equilibrium (pinAttached G owner n hn) T (extendPins (P := P) (n := n) x) ↔
      PinAdjustedEq G owner T x := by
  constructor
  · intro he u
    have h := he (.inl u)
    rw [pinAttached_core_count G owner n hn _ (fun _ _ => rfl)] at h
    exact h
  · intro hx
    rintro (u|⟨p,i|⟨i,b⟩⟩)
    · rw [pinAttached_core_count G owner n hn _ (fun _ _ => rfl)]
      exact hx u
    · change true = T (count (pinAttached G owner n hn) (extendPins x) (ring p i))
      apply Eq.symm
      apply ring_reply_true T hT
      · have hD : ring (U := U) p (ringNext i) ≠ ring p (ringPrev i) := by
          intro h
          exact ring_neighbors_ne hn i (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj h)).2)
        exact count_ge_two_of_distinct_active (pinAttached G owner n hn) (extendPins x) (ring p i)
          _ _ hD ⟨rfl,Or.inl rfl⟩ ⟨rfl,Or.inr (ringNext_prev i)⟩ rfl rfl
      · exact pin_ring_count_le_five G owner n hn _ p i
    · change false = T (count (pinAttached G owner n hn) (extendPins x) (pinLeaf p i b))
      rw [pinLeaf_count]
      exact (hT 1 (by decide)).symm

theorem pinAttached_all_profiles (G : SimpleGraph U) (owner : P → U) (n : ℕ) (hn : 3≤n)
    (T : ℕ → Bool) (hT : PrefixOK T) :
    (∃ y, Equilibrium (pinAttached G owner n hn) T y) ↔
      ∃ x, PinAdjustedEq G owner T x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨fun u => y (.inl u),fun u => ?_⟩
    have h := hy (.inl u)
    rw [pinAttached_core_count G owner n hn _ (fun p => (pin_internal_forced G owner n hn T hT y hy p).1)] at h
    exact h
  · rintro ⟨x,hx⟩
    exact ⟨extendPins x,(pinAttached_equilibrium_iff G owner n hn T hT x).mpr hx⟩

end CofiniteGoods
#print axioms CofiniteGoods.pinAttached_core_count
#print axioms CofiniteGoods.pinAttached_all_profiles

import FiniteCNF

namespace FiniteZeroGoods
open CofiniteGoods
open scoped Classical BigOperators
variable {V C : Type*} [Fintype V] [Fintype C]

abbrev NorCoreV (V C : Type*) (L P : ℕ) := FiniteCoreV V C L P ⊕ C

def touchesNor (u : FiniteCoreV V C L P) (c : C) : Prop :=
  u=clause c sRole ∨ u=clause c tRole

def norAdj (Pos Neg : C → V → Prop) (L P : ℕ) :
    NorCoreV V C L P → NorCoreV V C L P → Prop
  | .inl u,.inl v => coreAdj Pos Neg L P u v
  | .inl u,.inr c | .inr c,.inl u => touchesNor u c
  | .inr _,.inr _ => False

def norCore (Pos Neg : C → V → Prop) (L P : ℕ) : SimpleGraph (NorCoreV V C L P) where
  Adj := norAdj Pos Neg L P
  symm := by
    rintro (u|u) (v|v) h
    · exact (finiteCore Pos Neg L P).symm h
    all_goals exact h
  loopless := by
    rintro (u|u) h
    · exact (finiteCore Pos Neg L P).loopless _ h
    · exact h

def norWeights (Q : ℕ) : NorCoreV V C L P → ℕ := Sum.elim (coreWeight 1 Q) (fun _ => 1)

theorem norWeights_pos (Q : ℕ) (hQ : 0<Q) (v : NorCoreV V C L P) : 0<norWeights Q v := by
  rcases v with (v|v)
  · exact coreWeight_pos (by decide) hQ v
  · exact Nat.zero_lt_succ 0

noncomputable def norContribution (x : NorCoreV V C L P → Bool) (v : FiniteCoreV V C L P) : ℕ :=
  ∑ c, if touchesNor v c ∧ x (.inr c)=true then (1:ℕ) else 0

theorem nor_old_count (Pos Neg : C → V → Prop) (Q : ℕ) (x : NorCoreV V C L P → Bool)
    (u : FiniteCoreV V C L P) :
    weightedCount (norCore Pos Neg L P) (norWeights Q) x (.inl u) =
      weightedCount (finiteCore Pos Neg L P) (coreWeight 1 Q) (fun v => x (.inl v)) u +
        norContribution x u := by
  rw [weighted_as_sum,Fintype.sum_sum_type,weighted_as_sum (finiteCore Pos Neg L P),norContribution]
  rfl

theorem nor_contribution_s (x : NorCoreV V C L P → Bool) (c : C) :
    norContribution x (clause c sRole) = bit (x (.inr c)) := by
  unfold norContribution
  have he (d : C) : (if touchesNor (clause c sRole : FiniteCoreV V C L P) d ∧ x (.inr d)=true then (1:ℕ) else 0) =
      if c=d then bit (x (.inr d)) else 0 := by
    by_cases hd : c=d <;> simp [touchesNor,clause,sRole,tRole,hd,neutral_bit_if]
  simp_rw [he]
  exact stage_sum_eq c (fun d => bit (x (.inr d)))

theorem nor_contribution_t (x : NorCoreV V C L P → Bool) (c : C) :
    norContribution x (clause c tRole) = bit (x (.inr c)) := by
  unfold norContribution
  have he (d : C) : (if touchesNor (clause c tRole : FiniteCoreV V C L P) d ∧ x (.inr d)=true then (1:ℕ) else 0) =
      if c=d then bit (x (.inr d)) else 0 := by
    by_cases hd : c=d <;> simp [touchesNor,clause,sRole,tRole,hd,neutral_bit_if]
  simp_rw [he]
  exact stage_sum_eq c (fun d => bit (x (.inr d)))

theorem nor_contribution_leaf (x : NorCoreV V C L P → Bool) (c : C) (j : Fin L) :
    norContribution x (clause c (leafRole j)) = 0 := by
  simp [norContribution,touchesNor,clause,leafRole,sRole,tRole]

theorem nor_count (Pos Neg : C → V → Prop) (Q : ℕ) (x : NorCoreV V C L P → Bool) (c : C) :
    weightedCount (norCore Pos Neg L P) (norWeights Q) x (.inr c) =
      bit (x (.inl (clause c sRole))) + bit (x (.inl (clause c tRole))) := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type]
  have hZ : (∑ d : C, if (norCore Pos Neg L P).Adj (.inr c) (.inr d) ∧ x (.inr d)=true then norWeights Q (.inr d : NorCoreV V C L P) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    simp [norCore,norAdj]
  rw [hZ,add_zero]
  let s : FiniteCoreV V C L P := clause c sRole
  let t : FiniteCoreV V C L P := clause c tRole
  have he (u : FiniteCoreV V C L P) :
      (if (norCore Pos Neg L P).Adj (.inr c) (.inl u) ∧ x (.inl u)=true then norWeights Q (.inl u) else 0) =
        if u=s ∨ u=t then bit (x (.inl u)) else 0 := by
    by_cases hu : u=s
    · subst u
      simp [norCore,norAdj,s,touchesNor,norWeights,coreWeight,roleWeight,sRole,clause,neutral_bit_if]
    · by_cases ht : u=t
      · subst u
        simp [norCore,norAdj,t,touchesNor,norWeights,coreWeight,roleWeight,tRole,clause,neutral_bit_if]
      · have hN : ¬ touchesNor u c := fun h => h.elim hu ht
        simp [norCore,norAdj,hN,hu,ht]
  simp_rw [he]
  rw [←Finset.sum_filter]
  have hF : Finset.univ.filter (fun u : FiniteCoreV V C L P => u=s ∨ u=t) = {s,t} := by
    ext u
    simp
  have hNe : s≠t := by simp [s,t,clause,sRole,tRole]
  rw [hF,Finset.sum_pair hNe]

theorem no_nor_feedback (x : NorCoreV V C L P → Bool) (h : ∀ c, x (.inr c)=false)
    (u : FiniteCoreV V C L P) : norContribution x u = 0 := by
  simp [norContribution,h]

def extendNor (x : FiniteCoreV V C L P → Bool) : NorCoreV V C L P → Bool :=
  Sum.elim x (fun _ => false)

theorem nor_project (Pos Neg : C → V → Prop) (T : ℕ → Bool) (Q L P : ℕ)
    (x : NorCoreV V C L P → Bool) (hn : ∀ c, x (.inr c)=false)
    (hx : WeightedEq (norCore Pos Neg L P) (norWeights Q) T x) :
    WeightedEq (finiteCore Pos Neg L P) (coreWeight 1 Q) T (fun u => x (.inl u)) := by
  intro v
  have h := hx (.inl v)
  rwa [nor_old_count,no_nor_feedback x hn,add_zero] at h

theorem nor_extend (Pos Neg : C → V → Prop) (T : ℕ → Bool) (Q L P : ℕ)
    (x : FiniteCoreV V C L P → Bool)
    (hx : WeightedEq (finiteCore Pos Neg L P) (coreWeight 1 Q) T x)
    (hForced : ∀ c, ForcedClause x c) (h1 : T 1=false) :
    WeightedEq (norCore Pos Neg L P) (norWeights Q) T (extendNor x) := by
  rintro (v|c)
  · rw [nor_old_count,no_nor_feedback _ (fun _ => rfl),add_zero]
    exact hx v
  · rw [nor_count]
    change false=T (bit (x (clause c sRole))+bit (x (clause c tRole)))
    rw [(hForced c).1,(hForced c).2.1]
    exact h1.symm

end FiniteZeroGoods
#print axioms FiniteZeroGoods.nor_count
#print axioms FiniteZeroGoods.nor_project
#print axioms FiniteZeroGoods.nor_extend

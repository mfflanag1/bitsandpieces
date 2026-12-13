import FiniteLocal

namespace FiniteZeroGoods
open CofiniteGoods
open scoped Classical BigOperators
variable {V C : Type*} [Fintype V] [Fintype C]

abbrev ClauseRole (L P : ℕ) := Fin 2 ⊕ (Fin L ⊕ Fin P)
abbrev FiniteCoreV (V C : Type*) (L P : ℕ) := (V × Bool) ⊕ (C × ClauseRole L P)

def sRole : ClauseRole L P := .inl 0
def tRole : ClauseRole L P := .inl 1
def leafRole (i : Fin L) : ClauseRole L P := .inr (.inl i)
def fixedRole (i : Fin P) : ClauseRole L P := .inr (.inr i)

def rail (v : V) (anti : Bool) : FiniteCoreV V C L P := .inl (v,anti)
def clause (c : C) (r : ClauseRole L P) : FiniteCoreV V C L P := .inr (c,r)

def literal (Pos Neg : C → V → Prop) (q : V × Bool) (c : C) : Prop :=
  if q.2 then Neg c q.1 else Pos c q.1

def localClauseAdj : ClauseRole L P → ClauseRole L P → Prop
  | .inl i,.inl j => i≠j
  | .inl i,.inr (.inl _) | .inr (.inl _),.inl i => i=1
  | .inl i,.inr (.inr _) | .inr (.inr _),.inl i => i=0
  | .inr _,.inr _ => False

def coreAdj (Pos Neg : C → V → Prop) (L P : ℕ) :
    FiniteCoreV V C L P → FiniteCoreV V C L P → Prop
  | .inl q,.inl w => q.1=w.1 ∧ q.2≠w.2
  | .inl q,.inr (c,r) | .inr (c,r),.inl q => r=sRole ∧ literal Pos Neg q c
  | .inr (c,r),.inr (d,t) => c=d ∧ localClauseAdj r t

def finiteCore (Pos Neg : C → V → Prop) (L P : ℕ) : SimpleGraph (FiniteCoreV V C L P) where
  Adj := coreAdj Pos Neg L P
  symm := by
    rintro (q|⟨c,r⟩) (w|⟨d,t⟩) h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · refine ⟨h.1.symm,?_⟩
      have he := h.2
      rcases r with (r|(i|i)) <;> rcases t with (t|(j|j))
      · exact he.symm
      all_goals exact he
  loopless := by
    rintro (q|⟨c,r⟩) h
    · exact h.2 rfl
    · rcases r with (r|(r|r))
      · exact h.2 rfl
      all_goals exact h.2

def railWeight (b Q : ℕ) (anti : Bool) : ℕ := if anti then Q else b
def roleWeight (b : ℕ) : ClauseRole L P → ℕ
  | .inl _ => b
  | .inr _ => 1

def coreWeight (b Q : ℕ) : FiniteCoreV V C L P → ℕ
  | .inl q => railWeight b Q q.2
  | .inr (_,r) => roleWeight b r

theorem coreWeight_pos {b Q : ℕ} (hb : 0<b) (hQ : 0<Q) (v : FiniteCoreV V C L P) :
    0 < coreWeight b Q v := by
  rcases v with (⟨v,t⟩|⟨c,r⟩)
  · cases t <;> assumption
  · rcases r with (r|r)
    · exact hb
    · exact Nat.zero_lt_succ 0

noncomputable def railReadCount (Pos Neg : C → V → Prop) (b Q : ℕ)
    (x : FiniteCoreV V C L P → Bool) (c : C) : ℕ :=
  ∑ q : V × Bool, if literal Pos Neg q c ∧ x (.inl q) = true then railWeight b Q q.2 else 0

noncomputable def feedbackCount (Pos Neg : C → V → Prop) (b : ℕ)
    (x : FiniteCoreV V C L P → Bool) (q : V × Bool) : ℕ :=
  ∑ c : C, if literal Pos Neg q c ∧ x (clause c sRole) = true then b else 0

noncomputable def phaseCount {I : Type*} [Fintype I] (x : I → Bool) : ℕ :=
  ∑ i, bit (x i)

theorem stage_sum_ite {A : Type*} [Fintype A] (p : Prop) [Decidable p] (f : A → ℕ) :
    (∑ i, if p then f i else 0) = if p then (∑ i, f i) else 0 := by
  by_cases h : p <;> simp [h]

theorem stage_sum_eq {A : Type*} [Fintype A] [DecidableEq A] (a : A) (f : A → ℕ) :
    (∑ u, if a=u then f u else 0) = f a := by
  rw [←Finset.sum_filter]
  have he : (Finset.univ.filter (fun u => a=u)) = {a} := by
    ext u
    simp [eq_comm]
  rw [he,Finset.sum_singleton]

theorem stage_fin2_eq (i : Fin 2) : i=0 ∨ i=1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem clause_role_sum (b : ℕ) (x : ClauseRole L P → Bool) (r : ClauseRole L P) :
    (∑ t, if localClauseAdj r t ∧ x t=true then roleWeight b t else 0) =
    match r with
    | .inl i => if i=0 then bonus (x tRole) b + phaseCount (fun j => x (fixedRole j))
        else bonus (x sRole) b + phaseCount (fun j => x (leafRole j))
    | .inr (.inl _) => bonus (x tRole) b
    | .inr (.inr _) => bonus (x sRole) b := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  rcases r with (i|(i|i))
  · rcases stage_fin2_eq i with (rfl|rfl) <;>
      simp [localClauseAdj,sRole,tRole,roleWeight,phaseCount,
        leafRole,fixedRole,bonus,neutral_bit_if]
  · simp [localClauseAdj,sRole,tRole,roleWeight,bonus]
  · simp [localClauseAdj,sRole,tRole,roleWeight,bonus]

theorem clause_count (Pos Neg : C → V → Prop) (b Q : ℕ) (x : FiniteCoreV V C L P → Bool)
    (c : C) (r : ClauseRole L P) :
    weightedCount (finiteCore Pos Neg L P) (coreWeight b Q) x (clause c r) =
      (if r=sRole then railReadCount Pos Neg b Q x c else 0) +
        (∑ t, if localClauseAdj r t ∧ x (clause c t)=true then roleWeight b t else 0) := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type]
  congr 1
  · simp only [finiteCore,coreAdj,clause,coreWeight]
    unfold railReadCount
    by_cases h : r=sRole <;> simp [h]
  · rw [←Finset.univ_product_univ,Finset.sum_product]
    have he (d : C) (t : ClauseRole L P) :
        (if (finiteCore Pos Neg L P).Adj (clause c r) (.inr (d,t)) ∧ x (.inr (d,t))=true then
          coreWeight b Q (.inr (d,t) : FiniteCoreV V C L P) else 0) =
        if c=d then (if localClauseAdj r t ∧ x (clause d t)=true then roleWeight b t else 0) else 0 := by
      by_cases hd : c=d <;> simp [finiteCore,coreAdj,clause,coreWeight,hd]
    simp_rw [he,stage_sum_ite,stage_sum_eq]

theorem rail_count (Pos Neg : C → V → Prop) (b Q : ℕ) (x : FiniteCoreV V C L P → Bool)
    (v : V) (anti : Bool) :
    weightedCount (finiteCore Pos Neg L P) (coreWeight b Q) x (rail v anti) =
      bonus (x (rail v (!anti))) (railWeight b Q (!anti)) + feedbackCount Pos Neg b x (v,anti) := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type]
  congr 1
  · rw [←Finset.univ_product_univ,Finset.sum_product]
    have he (w : V) (t : Bool) :
        (if (finiteCore Pos Neg L P).Adj (rail v anti) (.inl (w,t)) ∧ x (.inl (w,t))=true then
          coreWeight b Q (.inl (w,t) : FiniteCoreV V C L P) else 0) =
        if v=w then (if anti≠t ∧ x (rail w t)=true then railWeight b Q t else 0) else 0 := by
      by_cases hd : v=w <;> simp [finiteCore,coreAdj,rail,coreWeight,hd]
    simp_rw [he,stage_sum_ite,stage_sum_eq]
    cases anti <;> simp [Fintype.sum_bool,railWeight,bonus]
  · rw [←Finset.univ_product_univ,Finset.sum_product]
    unfold feedbackCount
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : literal Pos Neg (v,anti) c
    · simp [hc,finiteCore,coreAdj,rail,clause,Fintype.sum_sum_type,Fin.sum_univ_two,sRole,coreWeight,roleWeight]
    · simp [hc,finiteCore,coreAdj,rail]

end FiniteZeroGoods
#print axioms FiniteZeroGoods.clause_count
#print axioms FiniteZeroGoods.rail_count

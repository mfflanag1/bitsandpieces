import PinTransport
import Equality

namespace CofiniteGoods
open scoped Classical BigOperators
variable {C D : Type*} [Fintype C] [Fintype D]

abbrev Wires (C D : Type*) := (C × Bool × Fin 3) ⊕ D
abbrev CoreV (C D : Type*) := Wires C D ⊕ (C × Fin 5)

def port (c : C) (b : Bool) (i : Fin 3) : Wires C D := .inl (c,b,i)
def center (b : Bool) : Fin 5 := if b then 3 else 0

def touches (w : Wires C D) (f : C × Fin 5) : Prop :=
  match w with
  | .inl (c,b,_) => f=(c,center b)
  | .inr _ => False

def localClauseEdge (i j : Fin 5) : Prop :=
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3)

def coreAdj (H : SimpleGraph (Wires C D)) : CoreV C D → CoreV C D → Prop
  | .inl w,.inl v => H.Adj w v
  | .inl w,.inr f | .inr f,.inl w => touches w f
  | .inr f,.inr h => f.1=h.1 ∧ localClauseEdge f.2 h.2

def coreGraph (H : SimpleGraph (Wires C D)) : SimpleGraph (CoreV C D) where
  Adj := coreAdj H
  symm := by
    rintro (w|f) (v|g) h
    · exact H.symm h
    · exact h
    · exact h
    · refine ⟨h.1.symm,?_⟩
      have h2 := h.2
      unfold localClauseEdge at h2 ⊢
      tauto
  loopless := by
    rintro (w|⟨c,l⟩) h
    · exact H.loopless w h
    · have h2 := h.2
      change localClauseEdge l l at h2
      have hh : ∀ j : Fin 5, ¬localClauseEdge j j := by
        intro j
        unfold localClauseEdge
        grind
      exact hh l h2

def hasOwnPin (w : Wires C D) : Bool :=
  match w with
  | .inl (_,b,_) => !b
  | .inr _ => true

abbrev PinKeys (C D : Type*) := {w : Wires C D // hasOwnPin w = true} ⊕ C

def coreOwner : PinKeys C D → CoreV C D
  | .inl w => .inl w.val
  | .inr c => .inr (c,3)

def clauseCount (x : CoreV C D → Bool) (c : C) (b : Bool) : ℕ :=
  count3 (x (.inl (port c b 0))) (x (.inl (port c b 1))) (x (.inl (port c b 2)))

def centerBonus (x : CoreV C D → Bool) (w : Wires C D) : ℕ :=
  match w with
  | .inl (c,b,_) => bit (x (.inr (c,center b)))
  | .inr _ => 0

def clauseInside (x : CoreV C D → Bool) (c : C) (l : Fin 5) : ℕ :=
  ![bit (x (.inr (c,1))), bit (x (.inr (c,0)))+bit (x (.inr (c,2))),
    bit (x (.inr (c,1))), bit (x (.inr (c,4))), bit (x (.inr (c,3)))] l

def clauseOutside (x : CoreV C D → Bool) (c : C) (l : Fin 5) : ℕ :=
  if l=0 then clauseCount x c false else if l=3 then clauseCount x c true else 0

theorem sum_eq_only {A : Type*} [Fintype A] [DecidableEq A] (a : A) (f : A → ℕ) :
    (∑ u, if a=u then f u else 0) = f a := by
  classical
  rw [←Finset.sum_filter]
  have he : (Finset.univ.filter (fun u => a = u)) = {a} := by ext u; simp [eq_comm]
  rw [he,Finset.sum_singleton]

theorem count_as_sum {A : Type*} [Fintype A] (G : SimpleGraph A) (x : A → Bool) (v : A) :
    count G x v = ∑ u, if G.Adj v u ∧ x u = true then (1:ℕ) else 0 := by
  simpa [constant_scale] using weighted_as_sum G (fun _ => 1) x v

theorem bit_if (b : Bool) : (if b=true then (1:ℕ) else 0) = bit b := by cases b <;> rfl

theorem count_core_wire (H : SimpleGraph (Wires C D)) (x : CoreV C D → Bool) (w : Wires C D) :
    count (coreGraph H) x (.inl w) = count H (fun u => x (.inl u)) w + centerBonus x w := by
  classical
  rw [count_as_sum,Fintype.sum_sum_type,count_as_sum H]
  congr 1
  rcases w with (⟨c,b,i⟩|w)
  · have he (z : C × Fin 5) :
        (if (coreGraph H).Adj (.inl (.inl (c,b,i))) (.inr z) ∧ x (.inr z)=true then (1:ℕ) else 0) =
        if (c,center b)=z then bit (x (.inr z)) else 0 := by
      by_cases hz : z=(c,center b)
      · simp [coreGraph,coreAdj,touches,hz,bit_if]
      · simp [coreGraph,coreAdj,touches,hz,Ne.symm hz]
    simp_rw [he]
    exact sum_eq_only (c,center b) (fun z => bit (x (.inr z)))
  · simp [coreGraph,coreAdj,touches,centerBonus]

theorem sum_ite_inner {A : Type*} [Fintype A] (p : Prop) [Decidable p] (f : A → ℕ) :
    (∑ i, if p then f i else 0) = if p then (∑ i, f i) else 0 := by
  by_cases h : p <;> simp [h]

theorem count_inside_sum (x : CoreV C D → Bool) (c : C) (l : Fin 5) :
    (∑ z : C × Fin 5, if c=z.1 ∧ localClauseEdge l z.2 ∧ x (.inr z)=true then (1:ℕ) else 0)
      = clauseInside x c l := by
  classical
  rw [←Finset.univ_product_univ,Finset.sum_product]
  have he (d : C) (k : Fin 5) :
      (if c=d ∧ localClauseEdge l k ∧ x (.inr (d,k)) = true then (1:ℕ) else 0) =
        if c=d then (if localClauseEdge l k then bit (x (.inr (d,k))) else 0) else 0 := by
    by_cases hd : c=d <;> by_cases hl : localClauseEdge l k <;> simp [hd,hl,bit_if]
  simp_rw [he]
  simp_rw [sum_ite_inner]
  rw [sum_eq_only]
  fin_cases l <;> simp [Fin.sum_univ_succ,localClauseEdge,clauseInside,Fin.succ]

theorem count_outside_sum (x : CoreV C D → Bool) (c : C) (l : Fin 5) :
    (∑ w : Wires C D, if touches w (c,l) ∧ x (.inl w)=true then (1:ℕ) else 0)
      = clauseOutside x c l := by
  classical
  rw [Fintype.sum_sum_type]
  have hZ : (∑ u : D, if touches (.inr u) (c,l) ∧ x (.inl (.inr u))=true then (1:ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    simp [touches]
  rw [hZ,add_zero,←Finset.univ_product_univ,Finset.sum_product]
  have he (d : C) (q : Bool × Fin 3) :
      (if touches (D := D) (.inl (d,q)) (c,l) ∧ x (.inl (.inl (d,q)))=true then (1:ℕ) else 0) =
        if c=d then (if l=center q.1 then bit (x (.inl (.inl (d,q)))) else 0) else 0 := by
    by_cases hd : c=d <;> by_cases hl : l=center q.1 <;> simp [touches,hd,hl,bit_if]
  simp_rw [he]
  simp_rw [sum_ite_inner]
  rw [sum_eq_only]
  rw [←Finset.univ_product_univ,Finset.sum_product]
  rw [Fintype.sum_bool]
  simp only [center,Bool.false_eq_true,↓reduceIte]
  fin_cases l <;> simp [Fin.sum_univ_three,clauseOutside,clauseCount,count3,port]

theorem count_core_clause (H : SimpleGraph (Wires C D)) (x : CoreV C D → Bool) (c : C) (l : Fin 5) :
    count (coreGraph H) x (.inr (c,l)) = clauseOutside x c l + clauseInside x c l := by
  rw [count_as_sum,Fintype.sum_sum_type]
  congr 1
  · exact count_outside_sum x c l
  · trans (∑ z : C × Fin 5, if c=z.1 ∧ localClauseEdge l z.2 ∧ x (.inr z)=true then (1:ℕ) else 0)
    · apply Finset.sum_congr rfl
      intro z _
      have he : (coreGraph H).Adj (.inr (c,l)) (.inr z) ∧ x (.inr z)=true ↔
          c=z.1 ∧ localClauseEdge l z.2 ∧ x (.inr z)=true := by
        change (c=z.1 ∧ localClauseEdge l z.2) ∧ x (.inr z)=true ↔ _
        rw [and_assoc]
      by_cases hz : c=z.1 ∧ localClauseEdge l z.2 ∧ x (.inr z)=true
      · rw [if_pos (he.mpr hz),if_pos hz]
      · rw [if_neg (mt he.mp hz),if_neg hz]
    · exact count_inside_sum x c l

end CofiniteGoods
#print axioms CofiniteGoods.count_core_wire
#print axioms CofiniteGoods.count_core_clause

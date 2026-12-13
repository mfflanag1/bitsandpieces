import Guard
import Gadgets

namespace CofiniteGoods
open scoped Classical BigOperators
variable {V : Type*} [Fintype V]

abbrev NeutralV (V : Type*) (L : ℕ) := Fin 2 ⊕ (V ⊕ Fin L)

def neutralAdj (G : SimpleGraph V) (reads : V → Prop) (L : ℕ) :
    NeutralV V L → NeutralV V L → Prop
  | .inl i,.inl j => i ≠ j
  | .inl i,.inr (.inl v) | .inr (.inl v),.inl i => i=0 ∧ reads v
  | .inl i,.inr (.inr _) | .inr (.inr _),.inl i => i=1
  | .inr (.inl v),.inr (.inl u) => G.Adj v u
  | .inr (.inl _),.inr (.inr _) | .inr (.inr _),.inr (.inl _) | .inr (.inr _),.inr (.inr _) => False

def neutralCore (G : SimpleGraph V) (reads : V → Prop) (L : ℕ) : SimpleGraph (NeutralV V L) where
  Adj := neutralAdj G reads L
  symm := by
    rintro (i|(v|v)) (j|(u|u)) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact G.symm h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (i|(v|v)) h
    · exact h rfl
    · exact G.loopless v h
    · exact h

def neutralWeights (b : ℕ) : NeutralV V L → ℕ
  | .inl _ => b
  | .inr _ => 1

abbrev stateS (x : NeutralV V L → Bool) : Bool := x (.inl 0)
abbrev stateT (x : NeutralV V L → Bool) : Bool := x (.inl 1)
abbrev logicalBits (x : NeutralV V L → Bool) : V → Bool := fun v => x (.inr (.inl v))
abbrev leafBits (x : NeutralV V L → Bool) : Fin L → Bool := fun v => x (.inr (.inr v))

noncomputable def readerCount (reads : V → Prop) (x : V → Bool) : ℕ :=
  ∑ v, if reads v ∧ x v = true then (1:ℕ) else 0

noncomputable def leafCount (x : Fin L → Bool) : ℕ := ∑ v, bit (x v)

theorem neutral_count_as_sum (G : SimpleGraph V) (x : V → Bool) (v : V) :
    count G x v = ∑ u, if G.Adj v u ∧ x u = true then (1:ℕ) else 0 := by
  simpa [constant_scale] using weighted_as_sum G (fun _ => 1) x v

theorem neutral_bit_if (b : Bool) : (if b=true then (1:ℕ) else 0) = bit b := by
  cases b <;> rfl

theorem neutral_center_count (G : SimpleGraph V) (reads : V → Prop) (b L : ℕ) (x : NeutralV V L → Bool) :
    weightedCount (neutralCore G reads L) (neutralWeights b) x (.inl 0) =
      bonus (stateT x) b + readerCount reads (logicalBits x) := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp [neutralCore,neutralAdj,neutralWeights,readerCount,bonus]

theorem neutral_aux_count (G : SimpleGraph V) (reads : V → Prop) (b L : ℕ) (x : NeutralV V L → Bool) :
    weightedCount (neutralCore G reads L) (neutralWeights b) x (.inl 1) =
      bonus (stateS x) b + leafCount (leafBits x) := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp [neutralCore,neutralAdj,neutralWeights,leafCount,bonus,neutral_bit_if]

theorem neutral_leaf_count (G : SimpleGraph V) (reads : V → Prop) (b L : ℕ) (x : NeutralV V L → Bool)
    (i : Fin L) :
    weightedCount (neutralCore G reads L) (neutralWeights b) x (.inr (.inr i)) =
      bonus (stateT x) b := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp [neutralCore,neutralAdj,neutralWeights,bonus]

theorem neutral_reader_count (G : SimpleGraph V) (reads : V → Prop) (b L : ℕ) (x : NeutralV V L → Bool)
    (v : V) :
    weightedCount (neutralCore G reads L) (neutralWeights b) x (.inr (.inl v)) =
      (if reads v then bonus (stateS x) b else 0) + count G (logicalBits x) v := by
  classical
  rw [weighted_as_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two,neutral_count_as_sum G]
  by_cases hv : reads v <;> simp [neutralCore,neutralAdj,neutralWeights,hv,bonus]

structure NeutralSamples (T : ℕ → Bool) (b L : ℕ) : Prop where
  different : T b ≠ T 0
  left : T L = T 0
  right : T (L+b) = T 0

theorem leaf_response (T : ℕ → Bool) (b : ℕ) (hd : T b ≠ T 0) (t : Bool) :
    T (bonus t b) = decide (t ≠ T 0) := by
  cases t <;> cases hT : T 0 <;> cases hb : T b <;> simp_all [bonus]

theorem neutral_internals_forced (G : SimpleGraph V) (reads : V → Prop) (T : ℕ → Bool) (b L : ℕ)
    (h : NeutralSamples T b L) (x : NeutralV V L → Bool)
    (hx : WeightedEq (neutralCore G reads L) (neutralWeights b) T x) :
    stateS x = false ∧ stateT x = T 0 ∧ ∀ i, leafBits x i = false := by
  have hLeaf (i : Fin L) : leafBits x i = T (bonus (stateT x) b) := by
    have he := hx (.inr (.inr i))
    rw [neutral_leaf_count] at he
    exact he
  have ht : stateT x = T 0 := by
    by_contra hn
    have hOne (i : Fin L) : leafBits x i = true := by
      have he := hLeaf i
      rw [leaf_response T b h.different,decide_eq_true hn] at he
      exact he
    have hLC : leafCount (leafBits x) = L := by simp [leafCount,hOne,bit]
    have he := hx (.inl 1)
    rw [neutral_aux_count,hLC] at he
    change stateT x = T (bonus (stateS x) b+L) at he
    cases hs : stateS x
    · exact hn (by simpa [bonus,hs,h.left] using he)
    · rw [hs] at he
      change stateT x = T (b+L) at he
      rw [Nat.add_comm,h.right] at he
      exact hn he
  have hOff (i : Fin L) : leafBits x i = false := by
    have he := hLeaf i
    rw [leaf_response T b h.different,ht] at he
    simpa using he
  have hLC : leafCount (leafBits x) = 0 := by simp [leafCount,hOff,bit]
  have hS : stateS x = false := by
    by_contra hn
    have hs : stateS x = true := by cases hE : stateS x <;> simp_all
    have he := hx (.inl 1)
    rw [neutral_aux_count,hLC] at he
    change stateT x = T (bonus (stateS x) b+0) at he
    rw [ht,hs] at he
    exact h.different (by simpa [bonus] using he.symm)
  exact ⟨hS,ht,hOff⟩

def neutralExtend (T : ℕ → Bool) (x : V → Bool) : NeutralV V L → Bool
  | .inl i => if i=0 then false else T 0
  | .inr (.inl v) => x v
  | .inr (.inr _) => false

theorem neutral_weighted_profile_iff (G : SimpleGraph V) (reads : V → Prop)
    (T : ℕ → Bool) (b L : ℕ) (h : NeutralSamples T b L) (x : NeutralV V L → Bool) :
    WeightedEq (neutralCore G reads L) (neutralWeights b) T x ↔
    stateS x = false ∧ stateT x = T 0 ∧ (∀ i, leafBits x i = false) ∧
      Equilibrium G T (logicalBits x) ∧ T (bonus (T 0) b + readerCount reads (logicalBits x)) = false := by
  constructor
  · intro hx
    obtain ⟨hs,ht,hl⟩ := neutral_internals_forced G reads T b L h x hx
    refine ⟨hs,ht,hl,fun v => ?_,?_⟩
    · have he := hx (.inr (.inl v))
      rw [neutral_reader_count,hs] at he
      simpa [bonus] using he
    · have he := hx (.inl 0)
      rw [neutral_center_count,ht] at he
      exact he.symm.trans hs
  · rintro ⟨hs,ht,hl,hCore,hRead⟩ (i|(v|v))
    · fin_cases i
      · change stateS x = T (weightedCount (neutralCore G reads L) (neutralWeights b) x (.inl 0))
        rw [neutral_center_count,hs,ht,hRead]
      · change stateT x = T (weightedCount (neutralCore G reads L) (neutralWeights b) x (.inl 1))
        rw [neutral_aux_count,hs,ht]
        simp [leafCount,hl,bit,bonus]
    · rw [neutral_reader_count,hs]
      simpa [bonus] using hCore v
    · rw [neutral_leaf_count,ht]
      change leafBits x v = T (bonus (T 0) b)
      rw [hl]
      rw [leaf_response T b h.different]
      simp

/-- One actual finite simple graph for a neutral condition on a reader set.
The center and auxiliary have b false twins each, private leaves are
ordinary vertices, and core vertices have one clone. -/
theorem neutral_connector_iff (G : SimpleGraph V) (reads : V → Prop)
    (T : ℕ → Bool) (b L : ℕ) (hb : 0<b) (h : NeutralSamples T b L) :
    (∃ x, Equilibrium (variableBlowup (neutralCore G reads L) (neutralWeights b)) T x ∧ Nontrivial x) ↔
      ∃ y, Equilibrium G T y ∧ T (bonus (T 0) b + readerCount reads y) = false ∧
        (T 0 = true ∨ Nontrivial y) := by
  have hp : ∀ v : NeutralV V L, 0<neutralWeights b v := by
    rintro (i|(v|v)) <;> simp [neutralWeights,hb]
  rw [variableBlowup_correspondence _ _ _ hp]
  constructor
  · rintro ⟨x,hx,hn⟩
    obtain ⟨hs,ht,hl,hE,hC⟩ := (neutral_weighted_profile_iff G reads T b L h x).mp hx
    refine ⟨logicalBits x,hE,hC,?_⟩
    obtain ⟨(i|(v|v)),hv⟩ := hn
    · fin_cases i
      · change stateS x = true at hv
        rw [hs] at hv
        contradiction
      · exact Or.inl (ht.symm.trans hv)
    · exact Or.inr ⟨v,hv⟩
    · have he := (hl v).symm.trans hv
      contradiction
  · rintro ⟨y,hE,hC,hN⟩
    let x : NeutralV V L → Bool := neutralExtend T y
    refine ⟨x,(neutral_weighted_profile_iff G reads T b L h x).mpr ⟨rfl,rfl,fun _ => rfl,hE,hC⟩,?_⟩
    rcases hN with (h0|⟨v,hv⟩)
    · exact ⟨.inl 1,h0⟩
    · exact ⟨.inr (.inl v),hv⟩

end CofiniteGoods
#print axioms CofiniteGoods.neutral_internals_forced
#print axioms CofiniteGoods.neutral_weighted_profile_iff
#print axioms CofiniteGoods.neutral_connector_iff

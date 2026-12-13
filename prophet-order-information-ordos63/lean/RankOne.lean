import Law

namespace ProphetOrder
variable {ι V : Type*} [DecidableEq ι] [CommSemiring V] [LinearOrder V] [IsStrictOrderedRing V]

/-- A fixed list of labels exposing every element of a finite set once. -/
inductive ListsExactly : Finset ι → List ι → Prop
  | nil : ListsExactly ∅ []
  | cons {S : Finset ι} {i : ι} {T : List ι} (hi : i ∈ S)
      (hT : ListsExactly (S.erase i) T) : ListsExactly S (i::T)

def IsKnownMinimum (L : ι → Law V) (S : Finset ι) (T : List ι) : Prop :=
  ListsExactly S T ∧ ∀ T', ListsExactly S T' → knownOne L T ≤ knownOne L T'

theorem known_min_exists (L : ι → Law V) (S : Finset ι) : ∃ T, IsKnownMinimum L S T := by
  classical
  suffices h : ∀ (n : ℕ) (S : Finset ι), S.card = n → ∃ T, IsKnownMinimum L S T from h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hCard
    by_cases hS : S.Nonempty
    · have hTail (i : ι) (hi : i ∈ S) : ∃ T, IsKnownMinimum L (S.erase i) T :=
        ih _ (hCard ▸ Finset.card_erase_lt_of_mem hi) _ rfl
      let T (i : ι) : List ι := if hi : i ∈ S then (hTail i hi).choose else []
      have hT (i : ι) (hi : i ∈ S) : IsKnownMinimum L (S.erase i) (T i) := by
        simpa only [T,dif_pos hi] using (hTail i hi).choose_spec
      obtain ⟨z,hz,hMin⟩ := Finset.exists_min_image S (fun i => knownOne L (i::T i)) hS
      refine ⟨z::T z,ListsExactly.cons hz (hT z hz).1,?_⟩
      intro U hU
      cases hU with
      | nil => simp at hS
      | @cons _ i U hi hu =>
        exact (hMin i hi).trans (lift_mono (L i) ((hT i hi).2 U hu))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      refine ⟨[],.nil,?_⟩
      intro U hu
      cases hu with
      | nil => exact le_rfl
      | cons hi _ => simp at hi

noncomputable def knownWorst (L : ι → Law V) (S : Finset ι) : V :=
  knownOne L (known_min_exists L S).choose

theorem knownWorst_min (L : ι → Law V) (S : Finset ι) (T : List ι) (h : ListsExactly S T) :
    knownWorst L S ≤ knownOne L T :=
  (known_min_exists L S).choose_spec.2 T h

theorem knownWorst_attained (L : ι → Law V) (S : Finset ι) :
    ∃ T, ListsExactly S T ∧ knownWorst L S = knownOne L T :=
  ⟨_,(known_min_exists L S).choose_spec.1,rfl⟩

theorem knownWorst_empty (L : ι → Law V) : knownWorst L ∅ = 0 := by
  obtain ⟨T,hT,h⟩ := knownWorst_attained L ∅
  cases hT with
  | nil => exact h
  | cons hi _ => simp at hi

theorem knownWorst_step_le (L : ι → Law V) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    knownWorst L S ≤ liftValue (L i) (knownWorst L (S.erase i)) := by
  obtain ⟨T,hT,hV⟩ := knownWorst_attained L (S.erase i)
  rw [hV]
  exact knownWorst_min L S (i::T) (.cons hi hT)

theorem knownWorst_step_attained (L : ι → Law V) (S : Finset ι) (hS : S.Nonempty) :
    ∃ i ∈ S, knownWorst L S = liftValue (L i) (knownWorst L (S.erase i)) := by
  obtain ⟨T,hT,hV⟩ := knownWorst_attained L S
  cases hT with
  | nil => simp at hS
  | @cons S i U hi hU =>
    exact ⟨i,hi,le_antisymm (knownWorst_step_le L S i hi)
      ((lift_mono (L i) (knownWorst_min L (S.erase i) U hU)).trans_eq hV.symm)⟩

/-- The adversary chooses a label before seeing its realization; after the
fresh conditional draw it may adapt to this value (and the earlier path).
Every label is exposed at most once. A branch is never a new conditional law. -/
inductive CausalOrder (V : Type*) : Finset ι → Type _
  | nil : CausalOrder V ∅
  | next {S : Finset ι} (i : ι) (hi : i ∈ S)
      (after : V → CausalOrder V (S.erase i)) : CausalOrder V S

noncomputable def thresholdPolicy (L : ι → Law V) (S : Finset ι) (i : ι) (x : V) : Bool :=
  decide (knownWorst L (S.erase i) ≤ x)

noncomputable def causalValue (L : ι → Law V) (rule : Finset ι → ι → V → Bool) :
    {S : Finset ι} → CausalOrder V S → V
  | _, .nil => 0
  | S, .next i _ a =>
    (L i).expect fun x => if rule S i x then x else causalValue L rule (a x)

/-- Same labeled policy for all causal orders; fixed order need not be disclosed. -/
theorem causal_threshold_guarantees (L : ι → Law V) {S : Finset ι} (P : CausalOrder V S) :
    knownWorst L S ≤ causalValue L (thresholdPolicy L) P := by
  induction P with
  | nil => rw [knownWorst_empty]; exact le_rfl
  | @next S i hi after ih =>
    apply (knownWorst_step_le L S i hi).trans
    unfold liftValue causalValue
    apply Law.expect_mono
    intro x
    change max x (knownWorst L (S.erase i)) ≤
      (if decide (knownWorst L (S.erase i) ≤ x) then x else causalValue L (thresholdPolicy L) (after x))
    simp only [decide_eq_true_eq]
    by_cases h : knownWorst L (S.erase i) ≤ x
    · simp [h]
    · simpa only [if_neg h,max_eq_right (le_of_not_ge h)] using ih x

/-- A deterministic announced order is a special case of a causal plan. -/
theorem lists_nil_eq {S : Finset ι} (h : ListsExactly S []) : S = ∅ := by
  cases h
  rfl

theorem lists_cons_parts {S : Finset ι} {i : ι} {T : List ι}
    (h : ListsExactly S (i::T)) : i ∈ S ∧ ListsExactly (S.erase i) T := by
  cases h with
  | cons hi hT => exact ⟨hi,hT⟩

def ListsExactly.toCausal : {S : Finset ι} → {T : List ι} → ListsExactly S T → CausalOrder V S
  | _, [], h => Eq.mp (congrArg (CausalOrder V) (lists_nil_eq h).symm) (.nil : CausalOrder V ∅)
  | _, i::_, h => .next i (lists_cons_parts h).1 (fun _ => toCausal (lists_cons_parts h).2)

theorem fixed_causal_rule_le (L : ι → Law V) (f : Finset ι → ι → V → Bool)
    {S : Finset ι} {T : List ι} (h : ListsExactly S T) :
    causalValue L f (h.toCausal : CausalOrder V S) ≤ knownOne L T := by
  induction h with
  | nil => exact le_rfl
  | @cons S i T hi hT ih =>
    unfold ListsExactly.toCausal causalValue knownOne liftValue
    apply Law.expect_mono
    intro x
    split
    · exact le_max_left ..
    · exact ih.trans (le_max_right ..)

theorem labeled_causal_minimax (L : ι → Law V) (S : Finset ι) :
    (∃ f : Finset ι → ι → V → Bool, ∀ P : CausalOrder V S,
      knownWorst L S ≤ causalValue L f P) ∧
    (∃ (T : List ι) (h : ListsExactly S T), knownOne L T = knownWorst L S ∧
      ∀ f : Finset ι → ι → V → Bool, causalValue L f (h.toCausal : CausalOrder V S) ≤ knownWorst L S) := by
  refine ⟨⟨thresholdPolicy L,causal_threshold_guarantees L⟩,?_⟩
  obtain ⟨T,hT,hV⟩ := knownWorst_attained L S
  exact ⟨T,hT,hV.symm,fun f => (fixed_causal_rule_le L f hT).trans_eq hV.symm⟩

end ProphetOrder

#print axioms ProphetOrder.known_min_exists
#print axioms ProphetOrder.knownWorst_step_attained
#print axioms ProphetOrder.causal_threshold_guarantees
#print axioms ProphetOrder.labeled_causal_minimax

import RankOne

namespace ProphetOrder
variable {ι V : Type*} [DecidableEq ι] [CommSemiring V] [LinearOrder V] [IsStrictOrderedRing V]

abbrev HistoryPolicy (ι V : Type*) :=
  List (ι × V) → Finset ι → ι → V → Bool

noncomputable def historyValue (L : ι → Law V) (f : HistoryPolicy ι V) :
    {S : Finset ι} → CausalOrder V S → List (ι × V) → V
  | _, .nil, _ => 0
  | S, .next i _ after, hist =>
    (L i).expect fun x =>
      if f hist S i x then x else historyValue L f (after x) ((i,x)::hist)

noncomputable def historyThreshold (L : ι → Law V) : HistoryPolicy ι V :=
  fun _ => thresholdPolicy L

theorem history_threshold_value_eq (L : ι → Law V) {S : Finset ι} (P : CausalOrder V S)
    (hist : List (ι × V)) :
    historyValue L (historyThreshold L) P hist = causalValue L (thresholdPolicy L) P := by
  induction P generalizing hist with
  | nil => rfl
  | next i hi after ih =>
    simp only [historyValue,causalValue,historyThreshold,ih]

theorem fixed_history_rule_le (L : ι → Law V) (f : HistoryPolicy ι V)
    {S : Finset ι} {T : List ι} (h : ListsExactly S T) (hist : List (ι × V)) :
    historyValue L f (h.toCausal : CausalOrder V S) hist ≤ knownOne L T := by
  induction h generalizing hist with
  | nil => exact le_rfl
  | @cons S i T hi hT ih =>
    unfold ListsExactly.toCausal historyValue knownOne liftValue
    apply Law.expect_mono
    intro x
    split
    · exact le_max_left ..
    · exact (ih ((i,x)::hist)).trans (le_max_right ..)

/-- A single labeled threshold policy attains the worst known-order optimum.
The matching upper bound quantifies over every policy that uses the complete
past of observed labels and values. No unexposed draw enters either policy. -/
theorem labeled_history_minimax (L : ι → Law V) (S : Finset ι) :
    (∃ f : HistoryPolicy ι V, ∀ P : CausalOrder V S, knownWorst L S ≤ historyValue L f P []) ∧
    (∃ (T : List ι) (h : ListsExactly S T), knownOne L T = knownWorst L S ∧
      ∀ f : HistoryPolicy ι V, historyValue L f (h.toCausal : CausalOrder V S) [] ≤ knownWorst L S) := by
  refine ⟨⟨historyThreshold L,fun P => ?_⟩,?_⟩
  · rw [history_threshold_value_eq]
    exact causal_threshold_guarantees L P
  · obtain ⟨T,hT,hV⟩ := knownWorst_attained L S
    exact ⟨T,hT,hV.symm,fun f => (fixed_history_rule_le L f hT []).trans_eq hV.symm⟩

end ProphetOrder

#print axioms ProphetOrder.fixed_history_rule_le
#print axioms ProphetOrder.labeled_history_minimax

import History
import Randomized

namespace ProphetOrder
variable {ι : Type*} [DecidableEq ι]

structure RealHistoryPolicy (ι : Type*) where
  takeProb : List (ι × ℝ) → Finset ι → ι → ℝ → ℝ
  nonneg : ∀ h S i x, 0 ≤ takeProb h S i x
  leOne : ∀ h S i x, takeProb h S i x ≤ 1

noncomputable def randomHistoryValue (L : ι → Law ℝ) (f : RealHistoryPolicy ι) :
    {S : Finset ι} → CausalOrder ℝ S → List (ι × ℝ) → ℝ
  | _,.nil,_ => 0
  | S,.next i _ after,hist =>
    (L i).expect fun x =>
      f.takeProb hist S i x * x +
      (1-f.takeProb hist S i x)*randomHistoryValue L f (after x) ((i,x)::hist)

def RealHistoryPolicy.ofDeterministic (f : HistoryPolicy ι ℝ) : RealHistoryPolicy ι where
  takeProb h S i x := if f h S i x then 1 else 0
  nonneg := by intros; split <;> norm_num
  leOne := by intros; split <;> norm_num

theorem deterministic_history_value (L : ι → Law ℝ) (f : HistoryPolicy ι ℝ)
    {S : Finset ι} (P : CausalOrder ℝ S) (hist : List (ι × ℝ)) :
    randomHistoryValue L (RealHistoryPolicy.ofDeterministic f) P hist = historyValue L f P hist := by
  induction P generalizing hist with
  | nil => rfl
  | next i hi after ih =>
    unfold randomHistoryValue historyValue
    simp only [ih]
    simp only [RealHistoryPolicy.ofDeterministic]
    congr
    funext x
    split <;> simp_all

theorem fixed_random_history_rule_le (L : ι → Law ℝ) (f : RealHistoryPolicy ι)
    {S : Finset ι} {T : List ι} (h : ListsExactly S T) (hist : List (ι × ℝ)) :
    randomHistoryValue L f (h.toCausal : CausalOrder ℝ S) hist ≤ knownOne L T := by
  induction h generalizing hist with
  | nil => exact le_rfl
  | @cons S i T hi hT ih =>
    unfold ListsExactly.toCausal randomHistoryValue knownOne liftValue
    apply Law.expect_mono
    intro x
    exact weighted_max_le _ _ _ _ _ (f.nonneg hist S i x) (f.leOne hist S i x)
      le_rfl (ih ((i,x)::hist))

theorem labeled_random_history_minimax (L : ι → Law ℝ) (S : Finset ι) :
    (∃ f : RealHistoryPolicy ι, ∀ P : CausalOrder ℝ S, knownWorst L S ≤ randomHistoryValue L f P []) ∧
    (∃ (T : List ι) (h : ListsExactly S T), knownOne L T = knownWorst L S ∧
      ∀ f : RealHistoryPolicy ι, randomHistoryValue L f (h.toCausal : CausalOrder ℝ S) [] ≤ knownWorst L S) := by
  refine ⟨⟨RealHistoryPolicy.ofDeterministic (historyThreshold L),fun P => ?_⟩,?_⟩
  · rw [deterministic_history_value,history_threshold_value_eq]
    exact causal_threshold_guarantees L P
  · obtain ⟨T,hT,hV⟩ := knownWorst_attained L S
    exact ⟨T,hT,hV.symm,fun f => (fixed_random_history_rule_le L f hT []).trans_eq hV.symm⟩


/-- Independently sampling a finite lottery of schedules cannot lower the
guarantee. Uniform over all fixed permutations is an instance. -/
theorem labeled_schedule_lottery (L : ι → Law ℝ) (S : Finset ι)
    (plans : List (ℝ × CausalOrder ℝ S))
    (h₀ : ∀ p ∈ plans, 0 ≤ p.1) (h₁ : (plans.map Prod.fst).sum = 1) :
    knownWorst L S ≤
      (plans.map fun p => p.1 * historyValue L (historyThreshold L) p.2 []).sum := by
  let w := knownWorst L S
  have hSum : ∀ Z : List (ℝ × CausalOrder ℝ S),
      (Z.map fun p => p.1*w).sum = (Z.map Prod.fst).sum*w := by
    intro Z
    induction Z with
    | nil => simp
    | cons p Z ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]
  calc
    _ = (plans.map fun p => p.1*w).sum := by rw [hSum,h₁,one_mul]
    _ ≤ _ := List.sum_le_sum fun p hp => by
      apply mul_le_mul_of_nonneg_left _ (h₀ p hp)
      rw [history_threshold_value_eq]
      exact causal_threshold_guarantees L p.2

end ProphetOrder

#print axioms ProphetOrder.fixed_random_history_rule_le
#print axioms ProphetOrder.labeled_random_history_minimax

#print axioms ProphetOrder.labeled_schedule_lottery

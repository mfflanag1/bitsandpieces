import RankTwo

namespace ProphetOrder

private theorem rat_cast_sum (l : List ℚ) : ((l.sum : ℚ) : ℝ) = (l.map (fun x : ℚ => (x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

def Law.ratToReal (L : Law ℚ) : Law ℝ where
  atoms := L.atoms.map (fun p => ((p.1 : ℝ),(p.2 : ℝ)))
  weight_nonneg := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    change (0:ℝ) ≤ (q.1 : ℝ)
    exact_mod_cast L.weight_nonneg q hq
  value_nonneg := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    change (0:ℝ) ≤ (q.2 : ℝ)
    exact_mod_cast L.value_nonneg q hq
  mass := by
    rw [List.map_map]
    have hh := rat_cast_sum (L.atoms.map Prod.fst)
    rw [L.mass,Rat.cast_one,List.map_map] at hh
    exact hh.symm

theorem Law.expect_rat_cast (L : Law ℚ) (f : ℝ → ℝ) (g : ℚ → ℚ)
    (h : ∀ x : ℚ, f (x:ℝ) = (g x : ℝ)) :
    L.ratToReal.expect f = ((L.expect g : ℚ) : ℝ) := by
  unfold ratToReal expect
  rw [rat_cast_sum,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,h,Rat.cast_mul]

theorem knownCap_rat_cast {ι : Type*} (L : ι → Law ℚ) (T : List ι) (k : ℕ) :
    knownCap (fun i => (L i).ratToReal) T k = ((knownCap L T k : ℚ) : ℝ) := by
  induction T generalizing k with
  | nil => simp [knownCap]
  | cons i T ih =>
    cases k with
    | zero => simp [knownCap]
    | succ k =>
      rw [knownCap,knownCap]
      apply Law.expect_rat_cast
      intro x
      simp only [ih,Rat.cast_max,Rat.cast_add]

/-- A behavior strategy can randomize with any real probability, conditioned
on the revealed history and the latest draw. Future choices may depend on
the realized action, as the accept and reject branches are distinct. -/
inductive RealCapRule {ι : Type*} : List ι → ℕ → Type _
  | done (k : ℕ) : RealCapRule [] k
  | exhausted {i : ι} {T : List ι} : RealCapRule (i::T) 0
  | step {i : ι} {T : List ι} {k : ℕ} (prob : ℝ → ℝ)
      (h₀ : ∀ x, 0 ≤ prob x) (h₁ : ∀ x, prob x ≤ 1)
      (whenTake : ℝ → RealCapRule T k) (whenSkip : ℝ → RealCapRule T (k+1)) : RealCapRule (i::T) (k+1)

noncomputable def realRuleValue {ι : Type*} (L : ι → Law ℝ) : {T : List ι} → {k : ℕ} → RealCapRule T k → ℝ
  | _,_,.done _ => 0
  | _,_,.exhausted => 0
  | _,_,.step (i:=i) f _ _ p q => (L i).expect fun x =>
    f x * (x+realRuleValue L (p x))+(1-f x)*realRuleValue L (q x)

theorem weighted_max_le (p a b u v : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (ha : a ≤ u) (hb : b ≤ v) :
    p*a+(1-p)*b ≤ max u v := by
  have hA := mul_le_mul_of_nonneg_left (ha.trans (le_max_left u v)) h₀
  have hB := mul_le_mul_of_nonneg_left (hb.trans (le_max_right u v)) (sub_nonneg.mpr h₁)
  linarith

theorem real_rule_le {ι : Type*} (L : ι → Law ℝ) {T : List ι} {k : ℕ} (p : RealCapRule T k) :
    realRuleValue L p ≤ knownCap L T k := by
  induction p with
  | done _ => exact le_rfl
  | exhausted => exact le_rfl
  | step f h₀ h₁ p q hp hq =>
    unfold realRuleValue knownCap
    apply Law.expect_mono
    intro x
    exact (weighted_max_le _ _ _ _ _ (h₀ x) (h₁ x) (add_le_add_right (hp x) x) (hq x)).trans_eq
      (max_comm _ _)

namespace Four

def realLaw (i : Label) : Law ℝ := (law i).ratToReal

theorem realLaw_cast (T : List Label) (k : ℕ) :
    knownCap realLaw T k = ((knownCap law T k : ℚ) : ℝ) :=
  knownCap_rat_cast law T k

theorem real_suffix_exact :
    knownCap realLaw suffix₁ 1 = 50/8 ∧ knownCap realLaw suffix₁ 2 = 95/8 ∧
    knownCap realLaw suffix₂ 1 = 51/8 ∧ knownCap realLaw suffix₂ 2 = 94/8 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := suffix_exact
  norm_num [realLaw_cast,h₁,h₂,h₃,h₄]

theorem real_worst_known_value :
    (∀ l : List Label, l.Perm labels → (95/8 : ℝ) ≤ knownCap realLaw l 2) ∧
    ∃ l : List Label, l.Perm labels ∧ knownCap realLaw l 2 = 95/8 := by
  have h := worst_known_value
  constructor
  · intro l hl
    rw [realLaw_cast]
    have hR : (((95/8 : ℚ)) : ℝ) ≤ ((knownCap law l 2 : ℚ) : ℝ) := Rat.cast_le.mpr (h.1 l hl)
    simpa [Rat.cast_div] using hR
  · obtain ⟨l,hl,he⟩ := h.2
    refine ⟨l,hl,?_⟩
    rw [realLaw_cast]
    have he' := congrArg (fun x : ℚ => (x : ℝ)) he
    simpa [Rat.cast_div] using he'

noncomputable def realDisclosedPayoff (p : ℝ) {T : List Label} (a : RealCapRule T 1) (b : RealCapRule T 2) : ℝ :=
  p*((11/2 : ℝ)+realRuleValue realLaw a)+(1-p)*realRuleValue realLaw b

/-- Opponent draws one of two fixed orders before any realization. Even if
the suffix order is revealed after the first irrevocable action, the
average is below the minimum announced-order optimum. -/
theorem real_oblivious_hidden_order_obstruction (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ : RealCapRule suffix₁ 1) (b₁ : RealCapRule suffix₁ 2)
    (a₂ : RealCapRule suffix₂ 1) (b₂ : RealCapRule suffix₂ 2) :
    (realDisclosedPayoff p a₁ b₁ + realDisclosedPayoff p a₂ b₂)/2 ≤ 189/16 := by
  have h₁ := real_rule_le realLaw a₁
  have h₂ := real_rule_le realLaw b₁
  have h₃ := real_rule_le realLaw a₂
  have h₄ := real_rule_le realLaw b₂
  obtain ⟨hA,hB,hC,hD⟩ := real_suffix_exact
  rw [hA] at h₁
  rw [hB] at h₂
  rw [hC] at h₃
  rw [hD] at h₄
  have e₁ := mul_le_mul_of_nonneg_left (add_le_add_right h₁ (11/2:ℝ)) hp0
  have e₂ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp1)
  have e₃ := mul_le_mul_of_nonneg_left (add_le_add_right h₃ (11/2:ℝ)) hp0
  have e₄ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hp1)
  unfold realDisclosedPayoff
  linarith

theorem real_some_oblivious_suffix_loses (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ : RealCapRule suffix₁ 1) (b₁ : RealCapRule suffix₁ 2)
    (a₂ : RealCapRule suffix₂ 1) (b₂ : RealCapRule suffix₂ 2) :
    realDisclosedPayoff p a₁ b₁ ≤ 189/16 ∨ realDisclosedPayoff p a₂ b₂ ≤ 189/16 := by
  have hh := real_oblivious_hidden_order_obstruction p hp0 hp1 a₁ b₁ a₂ b₂
  by_cases h : realDisclosedPayoff p a₁ b₁ ≤ 189/16
  · exact Or.inl h
  · exact Or.inr (by linarith [lt_of_not_ge h])

theorem strict_real_gap : (189/16 : ℝ) < (95/8 : ℝ) := by norm_num


theorem real_first_draw_X (f : ℝ → ℝ) : (realLaw Label.X).expect f = f (11/2) := by
  unfold realLaw law Law.ratToReal Law.expect fairPair
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.cast_div,Rat.cast_ofNat]
  ring

/-- The first action is a function only of the visible label and value.
Only afterwards can the taker receive order-specific information. -/
structure HiddenFirstPolicy where
  firstProbability : Label → ℝ → ℝ
  first_nonneg : ∀ i x, 0 ≤ firstProbability i x
  first_le_one : ∀ i x, firstProbability i x ≤ 1
  takeSuffix₁ : RealCapRule suffix₁ 1
  skipSuffix₁ : RealCapRule suffix₁ 2
  takeSuffix₂ : RealCapRule suffix₂ 1
  skipSuffix₂ : RealCapRule suffix₂ 2

noncomputable def seenFirstPayoff (f : HiddenFirstPolicy) {T : List Label}
    (a : RealCapRule T 1) (b : RealCapRule T 2) : ℝ :=
  (realLaw Label.X).expect fun x =>
    f.firstProbability Label.X x * (x + realRuleValue realLaw a) +
    (1-f.firstProbability Label.X x)*realRuleValue realLaw b

theorem hidden_first_policy_obstruction (f : HiddenFirstPolicy) :
    (seenFirstPayoff f f.takeSuffix₁ f.skipSuffix₁ +
      seenFirstPayoff f f.takeSuffix₂ f.skipSuffix₂)/2 ≤ 189/16 := by
  simp only [seenFirstPayoff,real_first_draw_X]
  exact real_oblivious_hidden_order_obstruction
    (f.firstProbability Label.X (11/2)) (f.first_nonneg Label.X _) (f.first_le_one Label.X _) _ _ _ _

end Four
end ProphetOrder

#print axioms ProphetOrder.knownCap_rat_cast
#print axioms ProphetOrder.real_rule_le
#print axioms ProphetOrder.Four.real_worst_known_value
#print axioms ProphetOrder.Four.real_oblivious_hidden_order_obstruction
#print axioms ProphetOrder.Four.real_some_oblivious_suffix_loses

#print axioms ProphetOrder.Four.hidden_first_policy_obstruction

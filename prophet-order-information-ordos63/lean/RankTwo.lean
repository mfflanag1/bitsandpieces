import RankOne

namespace ProphetOrder

variable {ι V : Type*} [CommSemiring V] [LinearOrder V] [IsStrictOrderedRing V]

def knownCap (L : ι → Law V) : List ι → ℕ → V
  | [],_ => 0
  | i::T,k+1 => (L i).expect fun x => max (knownCap L T (k+1)) (x+knownCap L T k)
  | _::_,0 => 0

/-- Full information about the fixed suffix order is allowed. At each step
the taker's action and its continuation can depend on the current draw. -/
inductive CapRule (V : Type*) : List ι → ℕ → Type _
  | done (k : ℕ) : CapRule V [] k
  | exhausted {i : ι} {T : List ι} : CapRule V (i::T) 0
  | step {i : ι} {T : List ι} {k : ℕ} (take : V → Bool)
      (whenTake : V → CapRule V T k) (whenSkip : V → CapRule V T (k+1)) : CapRule V (i::T) (k+1)

def capRuleValue (L : ι → Law V) : {T : List ι} → {k : ℕ} → CapRule V T k → V
  | _,_,.done _ => 0
  | _,_,.exhausted => 0
  | _,_,.step (i:=i) a p q => (L i).expect fun x =>
    if a x then x+capRuleValue L (p x) else capRuleValue L (q x)

theorem cap_rule_le (L : ι → Law V) {T : List ι} {k : ℕ} (p : CapRule V T k) :
    capRuleValue L p ≤ knownCap L T k := by
  induction p with
  | done _ => exact le_rfl
  | exhausted => exact le_rfl
  | step a p q hp hq =>
    unfold capRuleValue knownCap
    apply Law.expect_mono
    intro x
    split
    · exact (add_le_add_right (hp x) x).trans (le_max_right ..)
    · exact (hq x).trans (le_max_left ..)

def capRuleOptimal (L : ι → Law V) : (T : List ι) → (k : ℕ) → CapRule V T k
  | [],k => .done k
  | _::_,0 => .exhausted
  | _::T,k+1 => .step (fun x => decide (knownCap L T (k+1) ≤ x+knownCap L T k))
      (fun _ => capRuleOptimal L T k) (fun _ => capRuleOptimal L T (k+1))

omit [IsStrictOrderedRing V] in
theorem cap_rule_optimal_value (L : ι → Law V) (T : List ι) (k : ℕ) :
    capRuleValue L (capRuleOptimal L T k) = knownCap L T k := by
  induction T generalizing k with
  | nil => rfl
  | cons i T ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [capRuleValue,capRuleOptimal,knownCap,ih,decide_eq_true_eq]
      congr
      funext x
      by_cases h : knownCap L T (k+1) ≤ x+knownCap L T k
      · simp [h]
      · simp [h,max_eq_left (le_of_not_ge h)]

namespace Four

inductive Label where
  | A | B | C | X
  deriving DecidableEq

open Label

def fairPair (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Law ℚ where
  atoms := [(1/2,a),(1/2,b)]
  weight_nonneg := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> norm_num
  value_nonneg := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact ha
    · exact hb
  mass := by norm_num

def law : Label → Law ℚ
  | A => fairPair 4 6 (by norm_num) (by norm_num)
  | B => fairPair 5 7 (by norm_num) (by norm_num)
  | C => fairPair 4 7 (by norm_num) (by norm_num)
  | X => fairPair (11/2) (11/2) (by norm_num) (by norm_num)

def suffix₁ : List Label := [A,B,C]
def suffix₂ : List Label := [B,A,C]
def labels : List Label := [A,B,C,X]

theorem suffix_exact :
    knownCap law suffix₁ 1 = 50/8 ∧ knownCap law suffix₁ 2 = 95/8 ∧
    knownCap law suffix₂ 1 = 51/8 ∧ knownCap law suffix₂ 2 = 94/8 := by
  decide +kernel

theorem all_24_lower :
    labels.permutations'.length = 24 ∧
    labels.permutations'.all (fun l => decide ((95/8 : ℚ) ≤ knownCap law l 2)) = true := by
  decide +kernel

theorem xabc_exact : knownCap law (X::suffix₁) 2 = 95/8 := by decide +kernel

theorem worst_known_value :
    (∀ l : List Label, l.Perm labels → (95/8 : ℚ) ≤ knownCap law l 2) ∧
    ∃ l : List Label, l.Perm labels ∧ knownCap law l 2 = 95/8 := by
  refine ⟨?_,X::suffix₁,?_,xabc_exact⟩
  · intro l hl
    exact of_decide_eq_true ((List.all_eq_true.mp all_24_lower.2) l (List.mem_permutations'.mpr hl))
  · decide +kernel

/-- Exact over-generous information model: the first deterministic X has
been seen with its label, but the hidden order is not known until after the
take/reject decision. The player may then use a different history-dependent,
order-aware rule in each suffix and for each initial action. The first
accept probability p must be common to the two orders. -/
def disclosedPayoff (p : ℚ) {T : List Label} (a : CapRule ℚ T 1) (b : CapRule ℚ T 2) : ℚ :=
  p*((11/2 : ℚ)+capRuleValue law a)+(1-p)*capRuleValue law b

theorem oblivious_hidden_order_obstruction (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ : CapRule ℚ suffix₁ 1) (b₁ : CapRule ℚ suffix₁ 2)
    (a₂ : CapRule ℚ suffix₂ 1) (b₂ : CapRule ℚ suffix₂ 2) :
    (disclosedPayoff p a₁ b₁ + disclosedPayoff p a₂ b₂)/2 ≤ 189/16 := by
  have h₁ := cap_rule_le law a₁
  have h₂ := cap_rule_le law b₁
  have h₃ := cap_rule_le law a₂
  have h₄ := cap_rule_le law b₂
  obtain ⟨hA,hB,hC,hD⟩ := suffix_exact
  rw [hA] at h₁
  rw [hB] at h₂
  rw [hC] at h₃
  rw [hD] at h₄
  have e₁ := mul_le_mul_of_nonneg_left (add_le_add_right h₁ (11/2:ℚ)) hp0
  have e₂ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp1)
  have e₃ := mul_le_mul_of_nonneg_left (add_le_add_right h₃ (11/2:ℚ)) hp0
  have e₄ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hp1)
  unfold disclosedPayoff
  linarith

theorem some_oblivious_suffix_loses (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ : CapRule ℚ suffix₁ 1) (b₁ : CapRule ℚ suffix₁ 2)
    (a₂ : CapRule ℚ suffix₂ 1) (b₂ : CapRule ℚ suffix₂ 2) :
    disclosedPayoff p a₁ b₁ ≤ 189/16 ∨ disclosedPayoff p a₂ b₂ ≤ 189/16 := by
  have hh := oblivious_hidden_order_obstruction p hp0 hp1 a₁ b₁ a₂ b₂
  by_cases h : disclosedPayoff p a₁ b₁ ≤ 189/16
  · exact Or.inl h
  · exact Or.inr (by linarith [lt_of_not_ge h])

theorem strict_rational_gap : (189/16 : ℚ) < 95/8 := by norm_num

end Four
end ProphetOrder

#print axioms ProphetOrder.cap_rule_le
#print axioms ProphetOrder.cap_rule_optimal_value
#print axioms ProphetOrder.Four.suffix_exact
#print axioms ProphetOrder.Four.all_24_lower
#print axioms ProphetOrder.Four.worst_known_value
#print axioms ProphetOrder.Four.oblivious_hidden_order_obstruction
#print axioms ProphetOrder.Four.some_oblivious_suffix_loses

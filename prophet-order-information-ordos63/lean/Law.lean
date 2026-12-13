import Mathlib.Tactic

namespace ProphetOrder

structure Law (V : Type*) [Zero V] [One V] [AddMonoid V] [LE V] where
  atoms : List (V × V)
  weight_nonneg : ∀ p ∈ atoms, 0 ≤ p.1
  value_nonneg : ∀ p ∈ atoms, 0 ≤ p.2
  mass : (atoms.map Prod.fst).sum = 1

variable {V : Type*} [CommSemiring V] [LinearOrder V] [IsStrictOrderedRing V]

def Law.expect (L : Law V) (f : V → V) : V :=
  (L.atoms.map fun p => p.1 * f p.2).sum

theorem Law.expect_mono (L : Law V) {f g : V → V} (h : ∀ x, f x ≤ g x) :
    L.expect f ≤ L.expect g :=
  List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p.2) (L.weight_nonneg p hp)

omit [IsStrictOrderedRing V] in
theorem Law.expect_const (L : Law V) (c : V) :
    L.expect (fun _ => c) = c := by
  have h : ∀ l : List (V × V), (l.map (fun p => p.1*c)).sum = (l.map Prod.fst).sum*c := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons,List.sum_cons,add_mul,ih]
  exact (h L.atoms).trans (by rw [L.mass,one_mul])

def liftValue (L : Law V) (b : V) : V := L.expect fun x => max x b

theorem lift_mono (L : Law V) {a b : V} (h : a ≤ b) :
    liftValue L a ≤ liftValue L b := L.expect_mono (fun _ => max_le_max_left _ h)

def knownOne {ι : Type*} (L : ι → Law V) : List ι → V
  | [] => 0
  | i::tail => liftValue (L i) (knownOne L tail)

/-- At a fixed order the taker observes x and may choose a continuation
depending on that x; no future draws are observed. -/
inductive KnownRule {ι : Type*} (V : Type*) : List ι → Type _
  | nil : KnownRule V []
  | step {i : ι} {T : List ι} (take : V → Bool) (after : V → KnownRule V T) : KnownRule V (i::T)

def knownRuleValue {ι : Type*} (L : ι → Law V) : {T : List ι} → KnownRule V T → V
  | _, .nil => 0
  | _, .step (i:=i) a k => (L i).expect fun x => if a x then x else knownRuleValue L (k x)

theorem known_rule_le {ι : Type*} (L : ι → Law V) {T : List ι} (P : KnownRule V T) :
    knownRuleValue L P ≤ knownOne L T := by
  induction P with
  | nil => exact le_rfl
  | step a k ih =>
    unfold knownRuleValue knownOne liftValue
    apply Law.expect_mono
    intro x
    split
    · exact le_max_left ..
    · exact (ih x).trans (le_max_right ..)

def knownRuleOptimal {ι : Type*} (L : ι → Law V) : (T : List ι) → KnownRule V T
  | [] => .nil
  | _::tail => .step (fun x => decide (knownOne L tail ≤ x)) (fun _ => knownRuleOptimal L tail)

omit [IsStrictOrderedRing V] in
theorem known_rule_optimal_value {ι : Type*} (L : ι → Law V) (T : List ι) :
    knownRuleValue L (knownRuleOptimal L T) = knownOne L T := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    simp only [knownRuleValue,knownRuleOptimal,knownOne,liftValue,ih,decide_eq_true_eq]
    congr
    funext x
    by_cases h : knownOne L T ≤ x
    · simp [h]
    · simp [h,max_eq_right (le_of_not_ge h)]

end ProphetOrder

#print axioms ProphetOrder.known_rule_le
#print axioms ProphetOrder.known_rule_optimal_value

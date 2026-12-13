import O1PathCounts

/-!
# Semantics of unfolding a ranked Boolean decision diagram

The analytic O1 proof uses that the unfolded root is a legal decision tree
with the certified number of leaves. This module proves this semantic bridge.
-/

-- Dependent match witnesses are used by the termination proofs.
set_option linter.unusedVariables false

namespace O1Unfolding

inductive DecisionTree (n : ℕ) where
  | leaf (value : Bool)
  | branch (index : Fin n) (low high : DecisionTree n)

namespace DecisionTree

def eval (x : Fin n → Bool) : DecisionTree n → Bool
  | .leaf b => b
  | .branch i low high => if x i then eval x high else eval x low

def leaves : DecisionTree n → ℕ
  | .leaf _ => 1
  | .branch _ low high => leaves low + leaves high

def internalNodes : DecisionTree n → ℕ
  | .leaf _ => 0
  | .branch _ low high => 1 + internalNodes low + internalNodes high

theorem internalNodes_add_one_eq_leaves (t : DecisionTree n) :
    t.internalNodes+1 = t.leaves := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ih1 ih2 =>
    simp only [internalNodes,leaves] at *
    omega

/-- Every tested coordinate at the root or below is at least the specified
bound, and along a branch indices increase strictly. -/
def OrderedFrom (k : ℕ) : DecisionTree n → Prop
  | .leaf _ => True
  | .branch i low high => k ≤ i.val ∧ OrderedFrom (i.val+1) low ∧ OrderedFrom (i.val+1) high

/-- Legal read-once trees may use different variable orders at different branches. -/
def ReadOnce (used : List (Fin n)) : DecisionTree n → Prop
  | .leaf _ => True
  | .branch i low high => i ∉ used ∧ ReadOnce (i :: used) low ∧ ReadOnce (i :: used) high

theorem OrderedFrom.readOnce {t : DecisionTree n} {k : ℕ} {used : List (Fin n)}
    (h : t.OrderedFrom k) (hused : ∀ i ∈ used, i.val < k) : t.ReadOnce used := by
  induction t generalizing k used with
  | leaf _ => trivial
  | branch i l r ihl ihr =>
    obtain ⟨hk,hl,hr⟩ := h
    have hused' : ∀ j ∈ i :: used, j.val < i.val + 1 := by
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · have := hused j hj
        omega
    exact ⟨fun hi => (Nat.not_lt_of_ge hk) (hused i hi), ihl hl hused', ihr hr hused'⟩

/-- A legal read-once tree with arbitrary branchwise order computes f. -/
def Represents (t : DecisionTree n) (f : (Fin n → Bool) → Bool) : Prop :=
  t.ReadOnce [] ∧ ∀ x, t.eval x = f x

/-- D is witnessed by a legal tree and is no larger than the size of any
legal tree computing the same Boolean function. -/
def IsMinSize (f : (Fin n → Bool) → Bool) (D : ℕ) : Prop :=
  (∃ t : DecisionTree n, t.Represents f ∧ t.internalNodes = D) ∧
  ∀ t : DecisionTree n, t.Represents f → D ≤ t.internalNodes

theorem exists_isMinSize {f : (Fin n → Bool) → Bool}
    (h : ∃ t : DecisionTree n, t.Represents f) : ∃ D, IsMinSize f D := by
  classical
  obtain ⟨t,ht⟩ := h
  have he : ∃ D, ∃ s : DecisionTree n, s.Represents f ∧ s.internalNodes = D :=
    ⟨t.internalNodes,t,ht,rfl⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  intro s hs
  exact Nat.find_min' he ⟨s,hs,rfl⟩

end DecisionTree

inductive Label (n : ℕ) (V : Type*) where
  | terminal (value : Bool)
  | branch (index : Fin n) (low high : V)

/-- An ordinary finite-depth BDD (no complemented edges). The rank proves
termination of recursive evaluation, counting, and tree unfolding. -/
structure RankedBDD (n : ℕ) (V : Type*) where
  label : V → Label n V
  rank : V → ℕ
  childRank : ∀ v i l r, label v = .branch i l r → rank l < rank v ∧ rank r < rank v

namespace RankedBDD

variable {n : ℕ} {V : Type*} (g : RankedBDD n V)

/-- Variable-order test after renumbering the variables in the chosen order.
Arcs to terminals need no index comparison. Jumps across levels are allowed. -/
def Ordered : Prop :=
  ∀ v i l r, g.label v = .branch i l r →
    ∀ u, u = l ∨ u = r → ∀ j l' r', g.label u = .branch j l' r' → i.val < j.val

def eval (g : RankedBDD n V) (x : Fin n → Bool) (v : V) : Bool :=
  match h : g.label v with
  | .terminal b => b
  | .branch i l r => if x i then g.eval x r else g.eval x l
termination_by g.rank v
decreasing_by
  · exact (g.childRank v _ _ _ h).2
  · exact (g.childRank v _ _ _ h).1

/-- The certified DAG count is defined independently of unfolding a tree. -/
def leafCount (g : RankedBDD n V) (v : V) : ℕ :=
  match h : g.label v with
  | .terminal _ => 1
  | .branch i l r => g.leafCount l + g.leafCount r
termination_by g.rank v
decreasing_by
  · exact (g.childRank v _ _ _ h).1
  · exact (g.childRank v _ _ _ h).2

def unfold (g : RankedBDD n V) (v : V) : DecisionTree n :=
  match h : g.label v with
  | .terminal b => .leaf b
  | .branch i l r => .branch i (g.unfold l) (g.unfold r)
termination_by g.rank v
decreasing_by
  · exact (g.childRank v _ _ _ h).1
  · exact (g.childRank v _ _ _ h).2

theorem unfold_eval (g : RankedBDD n V) (x : Fin n → Bool) (v : V) :
    (g.unfold v).eval x = g.eval x v := by
  cases h : g.label v with
  | terminal b => rw [unfold,eval,h]; rfl
  | branch i l r =>
    have hrank := g.childRank v i l r h
    rw [unfold,eval,h]
    simp only [DecisionTree.eval]
    split
    · exact g.unfold_eval x r
    · exact g.unfold_eval x l
termination_by g.rank v
decreasing_by
  all_goals first | exact hrank.1 | exact hrank.2

theorem unfold_leaves (g : RankedBDD n V) (v : V) : (g.unfold v).leaves = g.leafCount v := by
  cases h : g.label v with
  | terminal b => rw [unfold,leafCount,h]; rfl
  | branch i l r =>
    have hrank := g.childRank v i l r h
    rw [unfold,leafCount,h]
    simp only [DecisionTree.leaves]
    rw [g.unfold_leaves l, g.unfold_leaves r]
termination_by g.rank v
decreasing_by
  all_goals first | exact hrank.1 | exact hrank.2

theorem leafCount_terminal {v : V} {b : Bool} (h : g.label v = .terminal b) :
    g.leafCount v = 1 := by rw [leafCount,h]

theorem leafCount_branch {v : V} {i : Fin n} {l r : V} (h : g.label v = .branch i l r) :
    g.leafCount v = g.leafCount l + g.leafCount r := by rw [leafCount,h]

theorem unfold_orderedFrom (g : RankedBDD n V) (ho : g.Ordered) (v : V) (k : ℕ)
    (hk : ∀ i l r, g.label v = .branch i l r → k ≤ i.val) :
    (g.unfold v).OrderedFrom k := by
  cases h : g.label v with
  | terminal b => rw [unfold,h]; exact trivial
  | branch i l r =>
    have hrank := g.childRank v i l r h
    rw [unfold,h]
    refine ⟨hk i l r h, ?_, ?_⟩
    · apply g.unfold_orderedFrom ho l (i.val+1)
      intro j l' r' hj
      exact ho v i l r h l (Or.inl rfl) j l' r' hj
    · apply g.unfold_orderedFrom ho r (i.val+1)
      intro j l' r' hj
      exact ho v i l r h r (Or.inr rfl) j l' r' hj
termination_by g.rank v
decreasing_by
  all_goals first | exact hrank.1 | exact hrank.2

theorem unfold_represents (ho : g.Ordered) (v : V) :
    (g.unfold v).Represents (fun x => g.eval x v) := by
  refine ⟨(g.unfold_orderedFrom ho v 0 (fun _ _ _ _ => Nat.zero_le _)).readOnce (by simp),
    fun x => g.unfold_eval x v⟩

/-- The minimal read-once tree size for this BDD's Boolean function exists. -/
theorem exists_decisionTreeMinimum (ho : g.Ordered) (v : V) :
    ∃ D, DecisionTree.IsMinSize (fun x => g.eval x v) D :=
  DecisionTree.exists_isMinSize ⟨g.unfold v,g.unfold_represents ho v⟩

/-- The exact bridge hypothesis in the structural O1 checkpoint. -/
theorem decisionTreeMinimum_add_one_le_leafCount (ho : g.Ordered) (v : V)
    {D : ℕ} (hD : DecisionTree.IsMinSize (fun x => g.eval x v) D) :
    D + 1 ≤ g.leafCount v := by
  have hb := hD.2 (g.unfold v) (g.unfold_represents ho v)
  rw [← g.unfold_leaves v, ← DecisionTree.internalNodes_add_one_eq_leaves]
  omega


/-- Child accessors for the generic count sweep; their terminal values
are unused when certifying true branch nodes. -/
def lowKey (v : V) : V :=
  match g.label v with
  | .terminal _ => v
  | .branch _ l _ => l

def highKey (v : V) : V :=
  match g.label v with
  | .terminal _ => v
  | .branch _ _ r => r

/-- A genuine branch with distinct children in the earlier pool supplies
the exact count equation required by the structural checkpoint. -/
theorem readyNode_of_branch {pool : List V} {v l r : V} {i : Fin n}
    (hlabel : g.label v = .branch i l r) (hl : l ∈ pool) (hr : r ∈ pool)
    (hne : l ≠ r) :
    O1PathCounts.ReadyNode g.leafCount g.lowKey g.highKey pool v := by
  simpa [O1PathCounts.ReadyNode,lowKey,highKey,hlabel] using
    (show l ∈ pool ∧ r ∈ pool ∧ l ≠ r ∧
      g.leafCount v = g.leafCount l + g.leafCount r from ⟨hl,hr,hne,g.leafCount_branch hlabel⟩)

/-- An O1 counting schedule supplied alongside the ranked representation.
This does not assert that every reduced BDD admits such a schedule charging
exactly its minimum reachable node count. That is a separate graph lemma. -/
structure CertifiedSweep (root : V) where
  terminalFalse : V
  terminalTrue : V
  false_label : g.label terminalFalse = .terminal false
  true_label : g.label terminalTrue = .terminal true
  layers : List (List V)
  ready : O1PathCounts.ReadyLayers g.leafCount g.lowKey g.highKey
    [terminalFalse,terminalTrue] layers
  rootReady : O1PathCounts.ReadyNode g.leafCount g.lowKey g.highKey
    (O1PathCounts.sweptPool [terminalFalse,terminalTrue] layers) root

/-- Connect the semantic tree minimum to the checked strict small-budget
argument. The charged budget counts the supplied schedule, not a
claim that the BDD is an optimal reduced ordered representation. -/
theorem small_budget_strict (ho : g.Ordered) (v : V) (S : CertifiedSweep g v)
    (hn : 4 ≤ S.layers.length+1)
    (hB : 1+O1PathCounts.layerBudget S.layers ≤ 2*(S.layers.length+1)-2)
    {D : ℕ} (hD : DecisionTree.IsMinSize (fun x => g.eval x v) D) :
    (D:ℚ)/(1+(O1PathCounts.layerBudget S.layers:ℚ)) <
      ((2:ℚ)^(S.layers.length+1)-1)/(2*((S.layers.length:ℚ)+1)-1) :=
  O1PathCounts.small_budget_strict_of_unfolding
    (g.leafCount_terminal S.false_label) (g.leafCount_terminal S.true_label)
    S.ready S.rootReady hn hB (g.decisionTreeMinimum_add_one_le_leafCount ho v hD)

end RankedBDD

#print axioms O1Unfolding.RankedBDD.unfold_eval
#print axioms O1Unfolding.RankedBDD.unfold_leaves
#print axioms O1Unfolding.RankedBDD.unfold_represents
#print axioms O1Unfolding.RankedBDD.decisionTreeMinimum_add_one_le_leafCount

#print axioms O1Unfolding.RankedBDD.small_budget_strict

end O1Unfolding

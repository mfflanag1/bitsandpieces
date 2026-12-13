import O1CanonicalPresentation

namespace O1Unfolding.DecisionTree

open Function

def pruneKnown (known : Fin n → Option Bool) : DecisionTree n → DecisionTree n
  | .leaf b => .leaf b
  | .branch i l r =>
    match known i with
    | some false => pruneKnown known l
    | some true => pruneKnown known r
    | none => .branch i (pruneKnown (update known i (some false)) l)
        (pruneKnown (update known i (some true)) r)

theorem pruneKnown_eval (t : DecisionTree n) (known : Fin n → Option Bool)
    (x : Fin n → Bool) (hx : ∀ i b, known i = some b → x i = b) :
    (t.pruneKnown known).eval x = t.eval x := by
  induction t generalizing known with
  | leaf => rfl
  | branch i l r ihl ihr =>
    have hu : ∀ j b, update known i (some (x i)) j = some b → x j = b := by
      intro j b hj
      by_cases h : j = i
      · subst j
        simpa using hj
      · exact hx j b (by simpa [h] using hj)
    cases he : known i with
    | none =>
      have hl := ihl (update known i (some (x i))) hu
      have hr := ihr (update known i (some (x i))) hu
      cases hxi : x i <;> simp_all [eval,pruneKnown]
    | some b =>
      have hxi := hx i b he
      cases b <;> simp [pruneKnown,he,eval,hxi,ihl known hx,ihr known hx]

theorem pruneKnown_size (t : DecisionTree n) (known : Fin n → Option Bool) :
    (t.pruneKnown known).internalNodes ≤ t.internalNodes := by
  induction t generalizing known with
  | leaf => rfl
  | branch i l r ihl ihr =>
    simp only [internalNodes,pruneKnown]
    cases he : known i with
    | none =>
      have hl := ihl (update known i (some false))
      have hr := ihr (update known i (some true))
      simp only [internalNodes]
      omega
    | some b =>
      have hl := ihl known
      have hr := ihr known
      cases b <;> simp only <;> omega

theorem pruneKnown_readOnce (t : DecisionTree n) (known : Fin n → Option Bool)
    (used : List (Fin n)) (h : ∀ j, known j ≠ none ↔ j ∈ used) :
    (t.pruneKnown known).ReadOnce used := by
  induction t generalizing known used with
  | leaf => trivial
  | branch i l r ihl ihr =>
    have hnew (b : Bool) (j : Fin n) :
        update known i (some b) j ≠ none ↔ j ∈ i :: used := by
      by_cases e : j = i
      · subst j
        simp
      · simpa [e] using h j
    simp only [pruneKnown]
    cases he : known i with
    | none =>
      exact ⟨fun hm => (h i).2 hm he,ihl _ _ (hnew false),ihr _ _ (hnew true)⟩
    | some b =>
      cases b
      · exact ihl known used h
      · exact ihr known used h

def IsUnrestrictedMin (f : (Fin n → Bool) → Bool) (D : ℕ) : Prop :=
  (∃ t : DecisionTree n, (∀ x, t.eval x = f x) ∧ t.internalNodes = D) ∧
  ∀ t : DecisionTree n, (∀ x, t.eval x = f x) → D ≤ t.internalNodes

theorem minSize_iff_unrestricted {f : (Fin n → Bool) → Bool} {D : ℕ} :
    IsMinSize f D ↔ IsUnrestrictedMin f D := by
  constructor
  · intro h
    obtain ⟨t,ht,hsize⟩ := h.1
    refine ⟨⟨t,ht.2,hsize⟩,?_⟩
    intro s hs
    let k : Fin n → Option Bool := fun _ => none
    have ht' : (s.pruneKnown k).Represents f := by
      refine ⟨s.pruneKnown_readOnce k [] (by simp [k]),?_⟩
      intro x
      exact (s.pruneKnown_eval k x (by simp [k])).trans (hs x)
    exact (h.2 _ ht').trans (s.pruneKnown_size k)
  · intro h
    obtain ⟨t,ht,hsize⟩ := h.1
    let k : Fin n → Option Bool := fun _ => none
    have ht' : (t.pruneKnown k).Represents f := by
      refine ⟨t.pruneKnown_readOnce k [] (by simp [k]),?_⟩
      intro x
      exact (t.pruneKnown_eval k x (by simp [k])).trans (ht x)
    have hl := h.2 _ ht'.2
    have hh := t.pruneKnown_size k
    exact ⟨⟨_,ht',by omega⟩,fun s hs => h.2 s hs.2⟩

end O1Unfolding.DecisionTree

namespace O1Unfolding.CanonicalPresentation

theorem lemma_O1_unrestricted {n : ℕ} (hn : 3 ≤ n) (f : Key n) :
    ∃ D B, DecisionTree.IsUnrestrictedMin f D ∧ OrderedPresentation.IsMinimum (f := f) B ∧
      (D:ℚ)/(B:ℚ) ≤ RankedBDD.ratioThreshold n ∧
      ((D:ℚ)/(B:ℚ) = RankedBDD.ratioThreshold n ↔
        f = DecisionTree.oddParity ∨ f = (fun x => !DecisionTree.oddParity x)) := by
  obtain ⟨D,B,hD,hB,hb,he⟩ := lemma_O1 hn f
  exact ⟨D,B,DecisionTree.minSize_iff_unrestricted.1 hD,hB,hb,he⟩

#print axioms DecisionTree.minSize_iff_unrestricted
#print axioms lemma_O1_unrestricted

end O1Unfolding.CanonicalPresentation


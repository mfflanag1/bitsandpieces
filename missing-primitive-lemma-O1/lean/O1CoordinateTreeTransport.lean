import O1CanonicalEssentials
namespace O1Unfolding.DecisionTree

variable {m n : ℕ} (e : Fin m ↪ Fin n)

def relabel : DecisionTree m → DecisionTree n
  | .leaf v => .leaf v
  | .branch j a b => .branch (e j) (relabel a) (relabel b)

theorem relabel_eval (t : DecisionTree m) (x : Fin n → Bool) :
    (relabel e t).eval x = t.eval (fun j => x (e j)) := by
  induction t with
  | leaf => rfl
  | branch j a b ha hb => simp [relabel,eval,ha,hb]

@[simp] theorem relabel_size (t : DecisionTree m) :
    (relabel e t).internalNodes = t.internalNodes := by
  induction t <;> simp [relabel, internalNodes, *]

theorem relabel_readOnce (t : DecisionTree m) (used : List (Fin m)) (h : t.ReadOnce used) :
    (relabel e t).ReadOnce (used.map e) := by
  induction t generalizing used with
  | leaf => trivial
  | branch j a b ha hb =>
    obtain ⟨hj,hl,hr⟩ := h
    refine ⟨?_,ha (j::used) hl,hb (j::used) hr⟩
    intro he
    obtain ⟨k,hk,e'⟩ := List.mem_map.mp he
    exact hj (e.injective e' ▸ hk)

noncomputable def back (i : Fin n) : Option (Fin m) := by
  classical
  exact if h : ∃ j, e j = i then some (Classical.choose h) else none

theorem back_sound {i : Fin n} {j : Fin m} (h : back e i = some j) : e j = i := by
  classical
  unfold back at h
  split at h
  · rename_i hh
    have ee := Option.some.inj h
    exact ee ▸ Classical.choose_spec hh
  · cases h

theorem back_relabel (j : Fin m) : back e (e j) = some j := by
  classical
  unfold back
  split
  · rename_i hh
    congr
    apply e.injective
    exact Classical.choose_spec hh
  · rename_i hh
    exact (hh ⟨j,rfl⟩).elim

noncomputable def restrict (defaults : Fin n → Bool) : DecisionTree n → DecisionTree m
  | .leaf b => .leaf b
  | .branch i a b =>
    match back e i with
    | some j => .branch j (restrict defaults a) (restrict defaults b)
    | none => if defaults i then restrict defaults b else restrict defaults a

noncomputable def extend (defaults : Fin n → Bool) (x : Fin m → Bool) (i : Fin n) : Bool :=
  match back e i with
  | some j => x j
  | none => defaults i

theorem eval_restrict (d : Fin n → Bool) (t : DecisionTree n) (x : Fin m → Bool) :
    (restrict e d t).eval x = t.eval (extend e d x) := by
  induction t with
  | leaf => rfl
  | branch i a b ha hb =>
    cases he : back e i
    · simp only [restrict,eval,extend,he]
      split <;> assumption
    · simp [restrict,eval,extend,he,ha,hb]

theorem size_restrict (d : Fin n → Bool) (t : DecisionTree n) :
    (restrict e d t).internalNodes ≤ t.internalNodes := by
  induction t with
  | leaf => rfl
  | branch i a b ha hb =>
    simp only [restrict,internalNodes]
    cases he : back e i <;> simp only [internalNodes]
    · split <;> omega
    · omega

theorem readOnce_mono {t : DecisionTree m} {u v : List (Fin m)}
    (h : t.ReadOnce u) (hv : ∀ j ∈ v, j ∈ u) : t.ReadOnce v := by
  induction t generalizing u v with
  | leaf => trivial
  | branch i a b ha hb =>
    obtain ⟨hi,hla,hlb⟩ := h
    have hm (j : Fin m) (hj : j ∈ i::v) : j ∈ i::u := by
      rcases List.mem_cons.mp hj with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (hv j h)
    exact ⟨fun h => hi (hv i h),ha hla hm,hb hlb hm⟩

theorem readOnce_restrict (d : Fin n → Bool) (t : DecisionTree n) (used : List (Fin n))
    (h : t.ReadOnce used) : (restrict e d t).ReadOnce (used.filterMap (back e)) := by
  induction t generalizing used with
  | leaf => trivial
  | branch i a b ha hb =>
    obtain ⟨hi,hl,hr⟩ := h
    have hla := ha (i::used) hl
    have hlb := hb (i::used) hr
    simp only [restrict]
    cases he : back e i
    · simp only [List.filterMap_cons,he] at hla hlb ⊢
      split <;> assumption
    · rename_i j
      simp only [List.filterMap_cons,he] at hla hlb ⊢
      refine ⟨?_,hla,hlb⟩
      intro hmem
      obtain ⟨k,hk,hkj⟩ := List.mem_filterMap.mp hmem
      have eq : k = i := (back_sound e hkj).symm.trans (back_sound e he)
      exact hi (eq ▸ hk)

theorem minSize_preserved {f : (Fin n → Bool) → Bool} {f' : (Fin m → Bool) → Bool}
    (hfactor : ∀ x, f x = f' (fun j => x (e j))) {D D' : ℕ}
    (hD : IsMinSize f D) (hD' : IsMinSize f' D') : D = D' := by
  apply Nat.le_antisymm
  · obtain ⟨t,ht,hsize⟩ := hD'.1
    have ht' : (relabel e t).Represents f := by
      refine ⟨relabel_readOnce e t [] ht.1,?_⟩
      intro x
      rw [relabel_eval,ht.2, hfactor]
    have hle := hD.2 _ ht'
    simpa [hsize] using hle
  · obtain ⟨t,ht,hsize⟩ := hD.1
    let d : Fin n → Bool := fun _ => false
    have ht' : (restrict e d t).Represents f' := by
      refine ⟨readOnce_restrict e d t [] ht.1,?_⟩
      intro x
      rw [eval_restrict,ht.2,hfactor]
      congr
      funext j
      simp [extend,back_relabel]
    have hle := (hD'.2 _ ht').trans (size_restrict e d t)
    rwa [hsize] at hle

#print axioms minSize_preserved
end O1Unfolding.DecisionTree

namespace O1Unfolding.RankedBDD

open DecisionTree

variable {m n : ℕ} {V : Type*}

theorem eval_eq_of_agree_queries (g : RankedBDD n V) {root : V}
    (v : V) (hv : g.Reachable root v) (x y : Fin n → Bool)
    (h : ∀ u, g.Reachable root u → ∀ j l r, g.label u = .branch j l r → x j = y j) :
    g.eval x v = g.eval y v := by
  cases hl : g.label v with
  | terminal b => rw [eval,eval,hl]
  | branch j l r =>
    have hk := g.childRank v j l r hl
    rw [eval,eval,hl]
    change (if x j then g.eval x r else g.eval x l) = (if y j then g.eval y r else g.eval y l)
    rw [h v hv j l r hl]
    split
    · exact g.eval_eq_of_agree_queries r (.high hv hl) x y h
    · exact g.eval_eq_of_agree_queries l (.low hv hl) x y h
termination_by g.rank v
decreasing_by all_goals first | exact hk.1 | exact hk.2

theorem eval_factors_through_queries (g : RankedBDD n V) (root : V)
    (e : Fin m ↪ Fin n) (defaults x : Fin n → Bool)
    (hcover : ∀ v, g.Reachable root v → ∀ i l r, g.label v = .branch i l r →
      ∃ j, e j = i) :
    g.eval x root = g.eval (extend e defaults (fun j => x (e j))) root := by
  apply g.eval_eq_of_agree_queries root .root
  intro v hv i l r he
  obtain ⟨j,rfl⟩ := hcover v hv i l r he
  simp [extend,back_relabel]

#print axioms eval_factors_through_queries
end O1Unfolding.RankedBDD


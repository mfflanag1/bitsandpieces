import O1ParityOBDD

/-! Semantic canonicity and essential coordinates for fully reduced OBDDs. -/

namespace O1Unfolding.RankedBDD

open Function
open DecisionTree

variable {n : ℕ} {V : Type*} (g : RankedBDD n V)

theorem child_eval_update (ho : g.Ordered) {v : V} {i : Fin n} {l r : V}
    (h : g.label v = .branch i l r) (u : V) (hu : u = l ∨ u = r)
    (x : Fin n → Bool) (b : Bool) :
    g.eval (update x i b) u = g.eval x u := by
  apply g.eval_agree_above ho u (i.val+1)
  · intro j a c hj
    exact ho v i l r h u hu j a c hj
  · intro j hj
    have hne : j ≠ i := fun e => by subst j; omega
    exact update_of_ne hne _ _

theorem branch_eval_update (ho : g.Ordered) {v : V} {i : Fin n} {l r : V}
    (h : g.label v = .branch i l r) (x : Fin n → Bool) (b : Bool) :
    g.eval (update x i b) v = g.eval x (if b then r else l) := by
  rw [eval,h]
  change (if update x i b i then g.eval (update x i b) r else g.eval (update x i b) l) =
    g.eval x (if b then r else l)
  rw [update_self, g.child_eval_update ho h r (.inr rfl), g.child_eval_update ho h l (.inl rfl)]
  cases b <;> rfl

theorem branch_depends (ho : g.Ordered) {v : V} {i : Fin n} {l r : V}
    (h : g.label v = .branch i l r)
    (hne : (fun x => g.eval x l) ≠ (fun x => g.eval x r)) :
    g.Essential v i := by
  have hx : ∃ x, g.eval x l ≠ g.eval x r := by
    by_contra! hbad
    exact hne (funext hbad)
  obtain ⟨x,hx⟩ := hx
  refine ⟨update x i false,update x i true,?_,?_⟩
  · intro j hj
    simp [hj]
  · simpa [g.branch_eval_update ho h] using hx

theorem cannot_depend_below (ho : g.Ordered) (v : V) (i : Fin n)
    (ht : ∀ j l r, g.label v = .branch j l r → i.val+1 ≤ j.val) :
    ¬ g.Essential v i := by
  intro ⟨x,y,hxy,hne⟩
  apply hne
  exact g.eval_agree_above ho v (i.val+1) ht x y (fun j hj => hxy j (by
    intro e
    subst j
    omega))

theorem eval_eq_children (ho : g.Ordered) {u v : V} {i : Fin n} {a b c d : V}
    (hu : g.label u = .branch i a b) (hv : g.label v = .branch i c d)
    (he : ∀ x, g.eval x u = g.eval x v) :
    (∀ x, g.eval x a = g.eval x c) ∧ (∀ x, g.eval x b = g.eval x d) := by
  constructor
  · intro x
    simpa [g.branch_eval_update ho hu,g.branch_eval_update ho hv] using he (update x i false)
  · intro x
    simpa [g.branch_eval_update ho hu,g.branch_eval_update ho hv] using he (update x i true)

theorem reachable_eval_injective (g : RankedBDD n V) (ho : g.Ordered) {root : V}
    (hc : ∀ u v, g.Reachable root u → g.Reachable root v → g.label u = g.label v → u = v)
    (hd : ∀ v, g.Reachable root v → ∀ j l r, g.label v = .branch j l r → l ≠ r)
    (u v : V) (hu : g.Reachable root u) (hv : g.Reachable root v)
    (he : ∀ x, g.eval x u = g.eval x v) : u = v := by
  cases hul : g.label u with
  | terminal a =>
    cases hvl : g.label v with
    | terminal b =>
      have h := he (fun _ => false)
      rw [eval,eval,hul,hvl] at h
      exact hc u v hu hv (by rw [hul,hvl]; exact congrArg Label.terminal h)
    | branch j l r =>
      have hrank := g.childRank v j l r hvl
      have hne : (fun x => g.eval x l) ≠ (fun x => g.eval x r) := by
        intro e
        exact hd v hv j l r hvl
          (g.reachable_eval_injective ho hc hd l r (.low hv hvl) (.high hv hvl) (congrFun e))
      obtain ⟨x,y,hxy,hneq⟩ := g.branch_depends ho hvl hne
      exact (g.cannot_depend_below ho u j (by intro i a b h; rw [hul] at h; cases h)
        ⟨x,y,hxy,by simpa only [he] using hneq⟩).elim
  | branch i a b =>
    cases hvl : g.label v with
    | terminal c =>
      have hrank := g.childRank u i a b hul
      have hne : (fun x => g.eval x a) ≠ (fun x => g.eval x b) := by
        intro e
        exact hd u hu i a b hul
          (g.reachable_eval_injective ho hc hd a b (.low hu hul) (.high hu hul) (congrFun e))
      obtain ⟨x,y,hxy,hneq⟩ := g.branch_depends ho hul hne
      exact (g.cannot_depend_below ho v i (by intro j a b h; rw [hvl] at h; cases h)
        ⟨x,y,hxy,by simpa only [← he] using hneq⟩).elim
    | branch j c d =>
      have ranku := g.childRank u i a b hul
      have rankv := g.childRank v j c d hvl
      rcases lt_trichotomy i.val j.val with hij | hij | hji
      · have hne : (fun x => g.eval x a) ≠ (fun x => g.eval x b) := by
          intro e
          exact hd u hu i a b hul
            (g.reachable_eval_injective ho hc hd a b (.low hu hul) (.high hu hul) (congrFun e))
        obtain ⟨x,y,hxy,hneq⟩ := g.branch_depends ho hul hne
        exact (g.cannot_depend_below ho v i (by
          intro k l r h
          have hh := hvl.symm.trans h
          injection hh with ee
          exact ee ▸ hij)
          ⟨x,y,hxy,by simpa only [← he] using hneq⟩).elim
      · obtain rfl : i = j := Fin.ext hij
        obtain ⟨ha,hb⟩ := g.eval_eq_children ho hul hvl he
        have ee := g.reachable_eval_injective ho hc hd a c (.low hu hul) (.low hv hvl) ha
        have ef := g.reachable_eval_injective ho hc hd b d (.high hu hul) (.high hv hvl) hb
        exact hc u v hu hv (by rw [hul,hvl,ee,ef])
      · have hne : (fun x => g.eval x c) ≠ (fun x => g.eval x d) := by
          intro e
          exact hd v hv j c d hvl
            (g.reachable_eval_injective ho hc hd c d (.low hv hvl) (.high hv hvl) (congrFun e))
        obtain ⟨x,y,hxy,hneq⟩ := g.branch_depends ho hvl hne
        exact (g.cannot_depend_below ho u j (by
          intro k l r h
          have hh := hul.symm.trans h
          injection hh with ee
          exact ee ▸ hji)
          ⟨x,y,hxy,by simpa only [he] using hneq⟩).elim
termination_by max (g.rank u) (g.rank v)
decreasing_by
  all_goals simp only [max_lt_iff]
  all_goals omega


theorem residual_of_parent (ho : g.Ordered) {root v u : V} {i j : Fin n} {l r a b : V}
    (hv : g.label v = .branch i l r) (hu : g.label u = .branch j a b)
    (c : Bool) (hc : u = if c then r else l) (x : Fin n → Bool)
    (hx : g.ResidualAt root v x i.val) :
    g.ResidualAt root u (update x i c) j.val := by
  have huv : u = l ∨ u = r := by cases c <;> simp_all
  have hij := ho v i l r hv u huv j a b hu
  intro y hy
  have hmatch : ∀ t : Fin n, t.val < i.val → y t = x t := by
    intro t ht
    have hne : t ≠ i := fun e => by subst t; omega
    have hh := hy t (ht.trans hij)
    simpa [hne] using hh
  have hyi : y i = c := by simpa using hy i hij
  have hp := hx y hmatch
  rw [eval,hv] at hp
  change (if y i then g.eval y r else g.eval y l) = g.eval y root at hp
  rw [hyi] at hp
  rw [hc]
  cases c <;> simpa using hp

theorem reachable_prefix (ho : g.Ordered) {root v : V} (hv : g.Reachable root v) :
    ∀ i l r, g.label v = .branch i l r →
      ∃ x, g.ResidualAt root v x i.val := by
  induction hv with
  | root => exact fun _ _ _ _ => ⟨fun _ => false,fun _ _ => rfl⟩
  | @low v i l r hv hl ih =>
    intro j a b hh
    obtain ⟨x,hx⟩ := ih i l r hl
    exact ⟨_,g.residual_of_parent ho hl hh false rfl x hx⟩
  | @high v i l r hv hl ih =>
    intro j a b hh
    obtain ⟨x,hx⟩ := ih i l r hl
    exact ⟨_,g.residual_of_parent ho hl hh true rfl x hx⟩

theorem reachable_query_is_essential (ho : g.Ordered) {root v : V}
    (hc : ∀ u w, g.Reachable root u → g.Reachable root w → g.label u = g.label w → u = w)
    (hd : ∀ w, g.Reachable root w → ∀ j l r, g.label w = .branch j l r → l ≠ r)
    (hv : g.Reachable root v) {i : Fin n} {l r : V} (h : g.label v = .branch i l r) :
    g.Essential root i := by
  have hcc : (fun x => g.eval x l) ≠ (fun x => g.eval x r) := by
    intro e
    exact hd v hv i l r h
      (g.reachable_eval_injective ho hc hd l r (.low hv h) (.high hv h) (congrFun e))
  obtain ⟨x,y,hxy,hneq⟩ := g.branch_depends ho h hcc
  obtain ⟨pref,hpref⟩ := g.reachable_prefix ho hv i l r h
  let merge (u : Fin n → Bool) (j : Fin n) := if j.val < i.val then pref j else u j
  have hkeep (u : Fin n → Bool) : g.eval (merge u) v = g.eval u v := by
    apply g.eval_agree_above ho v i.val
    · intro j a b hj
      have hh := h.symm.trans hj
      injection hh with e
      subst j
      omega
    · intro j hj
      exact if_neg (not_lt.mpr hj)
  have hroot (u : Fin n → Bool) : g.eval (merge u) root = g.eval u v := by
    rw [← hpref (merge u) (fun j hj => if_pos hj),hkeep]
  refine ⟨merge x,merge y,?_,?_⟩
  · intro j hj
    simp [merge,hxy j hj]
  · rw [hroot,hroot]
    exact hneq

theorem essential_iff_reachable_query (ho : g.Ordered) {root : V}
    (hc : ∀ u w, g.Reachable root u → g.Reachable root w → g.label u = g.label w → u = w)
    (hd : ∀ v, g.Reachable root v → ∀ j l r, g.label v = .branch j l r → l ≠ r)
    (i : Fin n) :
    g.Essential root i ↔ ∃ v, g.Reachable root v ∧ ∃ l r, g.label v = .branch i l r := by
  constructor
  · exact g.queried_of_essential
  · rintro ⟨v,hv,l,r,h⟩
    exact g.reachable_query_is_essential ho hc hd hv h

#print axioms reachable_eval_injective
#print axioms reachable_prefix
#print axioms essential_iff_reachable_query

end O1Unfolding.RankedBDD


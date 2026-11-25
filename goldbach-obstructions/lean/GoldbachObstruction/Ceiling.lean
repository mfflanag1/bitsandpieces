import Mathlib

/-! Coverage by the six strict exponent tests in ceiling/coverage_oracle.py.
The allocations put each prime wholly into one slot. -/
namespace GoldbachObstruction.Ceiling

inductive Allocation : List ℝ → ℝ → ℝ → ℝ → Prop
  | nil : Allocation [] 0 0 0
  | first {xs u v w} (a) : Allocation xs u v w → Allocation (a::xs) (a+u) v w
  | second {xs u v w} (a) : Allocation xs u v w → Allocation (a::xs) u (a+v) w
  | third {xs u v w} (a) : Allocation xs u v w → Allocation (a::xs) u v (a+w)

private theorem totals {xs u v w} (A : Allocation xs u v w)
    (nn : ∀ a ∈ xs, 0 ≤ a) :
    u+v+w = xs.sum ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    ∀ a ∈ xs, a ≤ u ∨ a ≤ v ∨ a ≤ w := by
  induction A with
  | nil => simp
  | first a h ih | second a h ih | third a h ih =>
    obtain ⟨hs,hu,hv,hw,hm⟩ := ih (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    have ha := nn a (List.mem_cons_self)
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · first | left; linarith | right; left; linarith | right; right; linarith
    · intro x hx
      rcases hm x hx with h | h | h
      all_goals first | left; linarith | right; left; linarith | right; right; linarith

def MainProp (t u v w : ℝ) : Prop :=
  u < t ∧ 2*t+v+2*w < 1 ∧ 7/32+t+u+5*v+2*w < 2 ∧
    (1+2*(7/32))*t+u+(5-2*(7/32))*v+(2+2*(7/32))*w < 2

theorem level_ceiling {t u v w : ℝ} (h : MainProp t u v w) :
    u+v+w < 153/256 := by
  obtain ⟨h1,h2,h3,_⟩ := h
  linarith

theorem level_ceiling_sharp {M : ℝ} (hm : M < 153/256) :
    ∃ t u v w : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ MainProp t u v w ∧ M < u+v+w := by
  let e := min ((153/256 - M)/4) (1/100 : ℝ)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have h1 : e ≤ (153/256 - M)/4 := min_le_left _ _
  have h2 : e ≤ 1/100 := min_le_right _ _
  refine ⟨1/4, 1/4-e, 25/128-e, 39/256, ?_⟩
  unfold MainProp
  repeat' apply And.intro
  all_goals linarith

def Maynard (xs : List ℝ) : Prop :=
  ∃ u v w δ a₂ a₃ : ℝ, Allocation xs u v w ∧ 0 < δ ∧ δ < 1/1000 ∧
    40*δ < a₂ ∧ a₂ < 1/20-7*δ ∧ 1/10+12*δ-a₂ < a₃ ∧
    a₃ < 1/10-4*δ-3*a₂/5 ∧ v < a₂ ∧ w < a₃ ∧ u < 1/2+δ-a₂-a₃

/-- Lists of Möbius and smooth piece lengths retain multiplicities. -/
def Covered (xs mu smooth : List ℝ) : Prop :=
  xs.sum < 1/2 ∨ Maynard xs ∨
  (∃ m : ℝ, (∀ a ∈ xs, a ≤ m) ∧ 180*m < 7 ∧ xs.sum-1/2 < (7-180*m)/300) ∨
  (∃ a ∈ smooth, xs.sum < a) ∨
  (∃ a b : ℝ, [a,b].Sublist smooth ∧ 3*xs.sum < 2*(a+b)) ∨
  (∃ ts : List ℝ, ts.Sublist (mu ++ smooth) ∧ ts ≠ [] ∧
    ∃ u v w, Allocation xs u v w ∧ MainProp ts.sum u v w)

private theorem maynard_level {xs : List ℝ} (nn : ∀ a ∈ xs, 0 ≤ a) (h : Maynard xs) :
    xs.sum < 1/2+1/1000 := by
  obtain ⟨u,v,w,δ,a,b,A,_,hδ,_,_,_,_,hv,hw,hu⟩ := h
  linarith [(totals A nn).1]

/-- The two excluded intervals of Theorem A, including their endpoints. -/
theorem forbidden_intervals {xs : List ℝ} {y t u v w : ℝ} (hy : y ∈ xs)
    (nn : ∀ a ∈ xs, 0 ≤ a) (hy2 : 2-7/32-2*xs.sum ≤ 3*y)
    (A : Allocation xs u v w) (ht : (1/2-y ≤ t ∧ t ≤ y) ∨ 1-xs.sum ≤ t) :
    ¬ MainProp t u v w := by
  obtain ⟨hsum,hu,hv,hw,hm⟩ := totals A nn
  rintro ⟨h1,h2,h3,_⟩
  rcases ht with ⟨hl,hr⟩ | h
  · rcases hm y hy with h | h | h <;> linarith
  · linarith

private theorem quarter_block {xs : List ℝ} {y t u v w : ℝ} (hy : y ∈ xs)
    (nn : ∀ a ∈ xs, 0 ≤ a) (hs : 1/2 ≤ xs.sum) (hy1 : 1/4 ≤ y)
    (hy2 : 2-7/32-2*xs.sum ≤ 3*y) (A : Allocation xs u v w)
    (ht : t = 1/4 ∨ 1/2 ≤ t) : ¬ MainProp t u v w := by
  obtain ⟨hsum,hu,hv,hw,hm⟩ := totals A nn
  rintro ⟨h1,h2,h3,h4⟩
  rcases ht with rfl | ht
  · rcases hm y hy with h | h | h <;> linarith
  · linarith

private theorem uncovered {xs mu smooth : List ℝ} {y : ℝ} (hy : y ∈ xs)
    (nn : ∀ a ∈ xs, 0 ≤ a) (hs : 1/2 ≤ xs.sum) (hy1 : 1/4 ≤ y)
    (hy2 : 2-7/32-2*xs.sum ≤ 3*y) (hm : ¬Maynard xs)
    (one : ∀ a ∈ smooth, a ≤ 1/2)
    (two : ∀ a b, [a,b].Sublist smooth → a+b ≤ 1/2)
    (groups : ∀ ts : List ℝ, ts.Sublist (mu++smooth) → ts ≠ [] →
      ts.sum = 1/4 ∨ 1/2 ≤ ts.sum) : ¬ Covered xs mu smooth := by
  rintro (bv | may | ⟨m,ha,hp,_⟩ | ⟨a,ha,h⟩ | ⟨a,b,hab,h⟩ | ⟨ts,ht,hne,u,v,w,A,H⟩)
  · linarith
  · exact hm may
  · linarith [ha y hy]
  · linarith [one a ha]
  · linarith [two a b hab]
  · exact quarter_block hy nn hs hy1 hy2 A (groups ts ht hne) H

def QuarterCases (xs : List ℝ) : Prop :=
  ¬ Covered xs [1/4,1/4] [1/2] ∧
  ¬ Covered xs [1/4,1/4,1/4] [1/4] ∧
  ¬ Covered xs [1/4,1/4] [1/4,1/4]

private theorem quarter_cases {xs : List ℝ} {y : ℝ} (hy : y ∈ xs)
    (nn : ∀ a ∈ xs, 0 ≤ a) (hs : 1/2 ≤ xs.sum) (hy1 : 1/4 ≤ y)
    (hy2 : 2-7/32-2*xs.sum ≤ 3*y) (hm : ¬Maynard xs) : QuarterCases xs := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply uncovered hy nn hs hy1 hy2 hm
  all_goals first
    | solve | intro a ha; simp at ha; subst_vars; norm_num
    | solve | intro a b hab; casesm* List.Sublist _ (_ :: _) <;> casesm* List.Sublist _ [] <;> norm_num
    | intro ts ht hn
      simp only [List.cons_append, List.nil_append] at ht
      casesm* List.Sublist _ (_ :: _) <;> casesm* List.Sublist _ [] <;> norm_num at *

theorem theoremA {xs : List ℝ} {y : ℝ} (hy : y ∈ xs) (nn : ∀ a ∈ xs, 0 ≤ a)
    (hs : 1/2 + 1/1000 ≤ xs.sum) (hy1 : 1/4 ≤ y)
    (hy2 : 2-7/32-2*xs.sum ≤ 3*y) : QuarterCases xs :=
  quarter_cases hy nn (by linarith) hy1 hy2 (fun h => by linarith [maynard_level nn h])

theorem theoremA_family {xs : List ℝ} {y a b : ℝ} (hy : y ∈ xs) (nn : ∀ x ∈ xs, 0 ≤ x)
    (hs : 1/2 + 1/1000 ≤ xs.sum) (hy2 : 2-7/32-2*xs.sum ≤ 3*y)
    (ha : 1/2-y ≤ a ∧ a ≤ min y (1/3)) (hb : 1/2-y ≤ b ∧ b ≤ min y (1/3))
    (hpair : 1-xs.sum ≤ a+b ∧ a+b ≤ 1/2) :
    ¬ Covered xs [a,b] [1-a-b] := by
  have al := ha.1
  obtain ⟨ay,athird⟩ := le_min_iff.mp ha.2
  have bl := hb.1
  obtain ⟨by',bt⟩ := le_min_iff.mp hb.2
  obtain ⟨pl,pr⟩ := hpair
  rintro (bv | may | ⟨m,hm,hm',_⟩ | ⟨x,hx,h⟩ | ⟨x,z,hxz,h⟩ | ⟨ts,ht,hne,u,v,w,A,H⟩)
  · linarith
  · linarith [maynard_level nn may]
  · linarith [hm y hy]
  · simp at hx; linarith
  · casesm* List.Sublist _ (_ :: _) <;> casesm* List.Sublist _ []
  · refine forbidden_intervals hy nn hy2 A ?_ H
    simp only [List.cons_append, List.nil_append] at ht
    casesm* List.Sublist _ (_ :: _) <;> casesm* List.Sublist _ [] <;> simp only [List.sum_cons, List.sum_nil, add_zero] at * <;> try contradiction
    all_goals first | exact Or.inl ⟨by linarith, by linarith⟩ | right; linarith

noncomputable def quartet (ξ : ℝ) : List ℝ := [2/7+ξ,1/14+3*ξ,1/14+2*ξ,1/14+ξ]

private theorem quartet_slots {ξ u v w : ℝ} (hx : 0 ≤ ξ) (A : Allocation (quartet ξ) u v w)
    (hv : v < 1/20) (hw : w < 1/10) : 2/5 ≤ u := by
  unfold quartet at A
  casesm* Allocation _ _ _ _
  all_goals linarith

theorem quartet_uncovered (ξ : ℝ) (hx : 0 ≤ ξ) : QuarterCases (quartet ξ) := by
  have nn : ∀ a ∈ quartet ξ, 0 ≤ a := by
    intro a ha; simp [quartet] at ha; rcases ha with rfl|rfl|rfl|rfl <;> linarith
  apply quarter_cases (y := 2/7+ξ) (by simp [quartet]) nn
  · simp [quartet, List.sum_cons]; linarith
  · linarith
  · simp [quartet, List.sum_cons]; linarith
  · rintro ⟨u,v,w,δ,a,b,A,hδ,_,ha,ha',hb,hb',hv,hw,hu⟩
    have := quartet_slots hx A (by linarith) (by linarith)
    linarith

private theorem restrict_slots {xs : List ℝ} (extra : List ℝ) {u v w : ℝ}
    (nn : ∀ x ∈ extra, 0 ≤ x) (A : Allocation (extra ++ xs) u v w) :
    ∃ i j k, Allocation xs i j k ∧ i ≤ u ∧ j ≤ v ∧ k ≤ w := by
  induction extra generalizing u v w with
  | nil => exact ⟨u,v,w,A,le_rfl,le_rfl,le_rfl⟩
  | cons x tail ih =>
    have hx := nn x List.mem_cons_self
    have htail := fun y (hy : y ∈ tail) => nn y (List.mem_cons_of_mem x hy)
    cases A with
    | first _ A | second _ A | third _ A =>
      obtain ⟨i,j,k,B,hi,hj,hk⟩ := ih htail A
      exact ⟨i,j,k,B,by linarith,by linarith,by linarith⟩

theorem quartet_descendants (ξ : ℝ) (hx : 0 ≤ ξ) (extra : List ℝ)
    (nn : ∀ x ∈ extra, 0 ≤ x) : QuarterCases (extra ++ quartet ξ) := by
  have es := List.sum_nonneg nn
  have base : ∀ a ∈ quartet ξ, 0 ≤ a := by
    intro a ha; simp [quartet] at ha; rcases ha with rfl|rfl|rfl|rfl <;> linarith
  have allnn : ∀ a ∈ extra ++ quartet ξ, 0 ≤ a := by
    intro a ha; rcases List.mem_append.mp ha with h|h
    · exact nn a h
    · exact base a h
  apply quarter_cases (y := 2/7+ξ) (List.mem_append_right _ (by simp [quartet])) allnn
  · simp [quartet, List.sum_cons]; linarith
  · linarith
  · simp [quartet, List.sum_cons]; linarith
  · rintro ⟨u,v,w,δ,a,b,A,hδ,_,ha,ha',hb,hb',hv,hw,hu⟩
    obtain ⟨i,j,k,B,hi,hj,hk⟩ := restrict_slots extra nn A
    linarith [quartet_slots hx B (by linarith) (by linarith)]

end GoldbachObstruction.Ceiling


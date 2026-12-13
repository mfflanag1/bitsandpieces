import WeightedMycielskiSlack

open scoped BigOperators
namespace WeightedMycielski
noncomputable section

abbrev Lift (V : Type*) := Option (Bool × V)
variable {V : Type*}

def liftWeight (w : V → ℝ) (a : ℝ) : Lift V → ℝ
  | none => a
  | some (_,v) => w v

def liftMatrix (M : V → V → ℝ) (w : V → ℝ) (a : ℝ) :
    Lift V → Lift V → ℝ
  | none, none => 0
  | none, some (b,v) => if b then a*w v else 0
  | some (b,v), none => if b then a*w v else 0
  | some (b,v), some (c,u) => if b && c then 0 else M v u

def coloring (o c : V → Bool) (b : Bool) : Lift V → Bool
  | none => b
  | some (t,v) => if t then c v else o v

variable [Fintype V]

def total (w : V → ℝ) := ∑ v, w v
def edgeTotal (M : V → V → ℝ) := ∑ v, ∑ u, M v u

def colorMass (w : V → ℝ) (c : V → Bool) (b : Bool) :=
  ∑ v, if c v = b then w v else 0

def cross (M : V → V → ℝ) (c d : V → Bool) :=
  ∑ v, ∑ u, if c v = d u then M v u else 0

def defect (M : V → V → ℝ) (c : V → Bool) := cross M c c / 2

theorem total_lift (w : V → ℝ) (a : ℝ) :
    total (liftWeight w a) = 2*total w+a := by
  simp [total,Fintype.sum_option,Fintype.sum_prod_type,liftWeight]
  ring

theorem colorMass_partition (w : V → ℝ) (c : V → Bool) :
    colorMass w c false + colorMass w c true = total w := by
  unfold colorMass total
  rw [← Finset.sum_add_distrib]
  congr! 1 with v
  cases c v <;> simp

theorem colorMass_lift (w : V → ℝ) (a : ℝ) (o c : V → Bool) (b t : Bool) :
    colorMass (liftWeight w a) (coloring o c b) t =
      (if b=t then a else 0)+colorMass w o t+colorMass w c t := by
  simp [colorMass,Fintype.sum_option,Fintype.sum_prod_type,liftWeight,coloring]
  ring

theorem cross_lift (M : V → V → ℝ) (w : V → ℝ) (a : ℝ)
    (o c p q : V → Bool) (b t : Bool) :
    cross (liftMatrix M w a) (coloring o c b) (coloring p q t) =
      cross M o p + cross M o q + cross M c p +
        a * colorMass w q b + a * colorMass w c t := by
  unfold cross colorMass
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,coloring,liftMatrix,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    if_true,if_false,ite_self,Finset.sum_const_zero,add_zero,zero_add]
  simp only [Finset.sum_add_distrib]
  have qeq : (∑ v, if b = q v then a*w v else 0) = a * (∑ v, if q v = b then w v else 0) := by
    rw [Finset.mul_sum]
    congr! 1 with v
    by_cases e : q v = b
    · simp [e]
    · simp [e,Ne.symm e]
  have ceq : (∑ v, if c v = t then a*w v else 0) = a * (∑ v, if c v = t then w v else 0) := by
    rw [Finset.mul_sum]
    congr! 1 with v
    by_cases e : c v = t <;> simp [e]
  rw [qeq,ceq]
  ring

theorem min_colorMass (w : V → ℝ) (c : V → Bool) :
    ∃ b, colorMass w c b ≤ total w / 2 := by
  have h := colorMass_partition w c
  by_cases hh : colorMass w c false ≤ total w / 2
  · exact ⟨false,hh⟩
  · exact ⟨true,by linarith⟩

theorem lift_defect_bound (M : V → V → ℝ) (w : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (c : V → Bool) :
    ∃ c' : Lift V → Bool, defect (liftMatrix M w a) c' ≤
      3*defect M c+a*total w/2 := by
  obtain ⟨b,hb⟩ := min_colorMass w c
  refine ⟨coloring c c b,?_⟩
  unfold defect
  rw [cross_lift]
  have h := mul_le_mul_of_nonneg_left hb ha
  linarith

theorem colorMass_const (w : V → ℝ) (b t : Bool) :
    colorMass w (fun _ => b) t = if b=t then total w else 0 := by
  unfold colorMass total
  split <;> simp_all

theorem cross_const (M : V → V → ℝ) (b t : Bool) :
    cross M (fun _ => b) (fun _ => t) = if b=t then edgeTotal M else 0 := by
  unfold cross edgeTotal
  split <;> simp_all


def secondOriginal : Lift V → Bool := coloring (fun _ => false) (fun _ => true) false

def secondClone (b : Bool) : Lift V → Bool := coloring (fun _ => true) (fun _ => true) b

theorem special_cross_AA (M : V → V → ℝ) (w : V → ℝ) (u : ℝ) :
    cross (liftMatrix M w u) secondOriginal secondOriginal = edgeTotal M := by
  rw [secondOriginal,cross_lift]
  simp [cross_const,colorMass_const]

theorem special_cross_AB (M : V → V → ℝ) (w : V → ℝ) (u : ℝ) (b : Bool) :
    cross (liftMatrix M w u) secondOriginal (secondClone b) =
      edgeTotal M + (if b then u*total w else 0) := by
  rw [secondOriginal,secondClone,cross_lift]
  cases b <;> simp [cross_const,colorMass_const]

theorem special_cross_BA (M : V → V → ℝ) (w : V → ℝ) (u : ℝ) (b : Bool) :
    cross (liftMatrix M w u) (secondClone b) secondOriginal =
      edgeTotal M + (if b then u*total w else 0) := by
  rw [secondOriginal,secondClone,cross_lift]
  cases b <;> simp [cross_const,colorMass_const]

theorem special_clone_mass (w : V → ℝ) (u : ℝ) (b : Bool) :
    colorMass (liftWeight w u) (secondClone b) false = if b then 0 else u := by
  rw [secondClone,colorMass_lift]
  cases b <;> simp [colorMass_const]

theorem double_special_cut (M : V → V → ℝ) (w : V → ℝ) (u r : ℝ) (b : Bool) :
    defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r)
      (coloring secondOriginal (secondClone b) false) =
      3*edgeTotal M/2 + u * (if b then total w else r) := by
  unfold defect
  rw [cross_lift,special_cross_AA,special_cross_AB,special_cross_BA,special_clone_mass]
  cases b <;> simp <;> ring

theorem lift_cut_A (M : V → V → ℝ) (w : V → ℝ) (u r : ℝ)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (c : V → Bool) :
    ∃ c' : Lift (Lift V) → Bool,
      defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r) c' ≤
        9*defect M c+3*u*total w/2+r*(2*total w+u)/2 := by
  obtain ⟨b,hb⟩ := lift_defect_bound M w u hu c
  obtain ⟨e,he⟩ := lift_defect_bound (liftMatrix M w u) (liftWeight w u) r hr b
  rw [total_lift] at he
  exact ⟨e,by linarith⟩

theorem lift_cut_B (M : V → V → ℝ) (w : V → ℝ) (u r : ℝ) :
    ∃ c' : Lift (Lift V) → Bool,
      defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r) c' =
        3*edgeTotal M/2+u*min r (total w) := by
  by_cases h : r ≤ total w
  · exact ⟨_,by rw [double_special_cut (b := false),min_eq_left h]; rfl⟩
  · exact ⟨_,by rw [double_special_cut (b := true),min_eq_right (le_of_not_ge h)]; rfl⟩

theorem scaled_double_lift_cut (M : V → V → ℝ) (w : V → ℝ)
    (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (hW : 0 < total w)
    (he : edgeTotal M ≤ total w ^ 2 / 2)
    (c : V → Bool) (hc : defect M c ≤ total w ^ 2 / 25) :
    ∃ c' : Lift (Lift V) → Bool,
      defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r) c' ≤
        (999/25000:ℝ)*total (liftWeight (liftWeight w u) r)^2 := by
  obtain ⟨a,ha⟩ := lift_cut_A M w u r hu hr c
  obtain ⟨b,hb⟩ := lift_cut_B M w u r
  let W := total w
  have hw : W ≠ 0 := ne_of_gt hW
  have hm : W * mass (u/W) (r/W) = total (liftWeight (liftWeight w u) r) := by
    rw [total_lift,total_lift]
    change W * mass (u/W) (r/W) = 2*(2*W+u)+r
    unfold mass
    field_simp
    ring
  have hhA : W^2 * cutA (u/W) (r/W) =
      9*W^2/25+3*u*W/2+r*(2*W+u)/2 := by
    unfold cutA
    field_simp
    ring
  have hhB : W^2 * cutB (u/W) (r/W) = 3*W^2/4+u*min r W := by
    unfold cutB
    by_cases hn : r ≤ W
    · have hq : r/W ≤ 1 := (div_le_one hW).2 hn
      rw [min_eq_left hq,min_eq_left hn]
      field_simp
    · have hq : 1 ≤ r/W := (one_le_div hW).2 (le_of_not_ge hn)
      rw [min_eq_right hq,min_eq_right (le_of_not_ge hn)]
      field_simp
  have hA : defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r) a ≤
      W^2 * cutA (u/W) (r/W) := by
    rw [hhA]
    change defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r) a ≤
      9*total w ^ 2/25+3*u*total w/2+r*(2*total w+u)/2
    linarith
  have hB : defect (liftMatrix (liftMatrix M w u) (liftWeight w u) r) b ≤
      W^2 * cutB (u/W) (r/W) := by
    rw [hhB,hb]
    change 3*edgeTotal M/2+u*min r (total w) ≤ 3*total w^2/4+u*min r (total w)
    linarith
  have h := normalized_double_lift_bound (u/W) (r/W) (div_nonneg hu hW.le) (div_nonneg hr hW.le)
  have hL := mul_le_mul_of_nonneg_left h (sq_nonneg W)
  have target : W^2*((999/25000:ℝ)*mass (u/W) (r/W)^2) =
      (999/25000:ℝ)*total (liftWeight (liftWeight w u) r)^2 := by
    rw [← hm]
    ring
  rw [target] at hL
  by_cases hAB : cutA (u/W) (r/W) ≤ cutB (u/W) (r/W)
  · rw [min_eq_left hAB] at hL
    exact ⟨a,hA.trans hL⟩
  · rw [min_eq_right (le_of_not_ge hAB)] at hL
    exact ⟨b,hB.trans hL⟩

#print axioms cross_lift
#print axioms double_special_cut
#print axioms scaled_double_lift_cut

end
end WeightedMycielski


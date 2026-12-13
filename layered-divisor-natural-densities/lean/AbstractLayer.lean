import Mathlib.Tactic

open scoped BigOperators
namespace DivisorLayer

variable {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]

def colorSum (w : α → ℕ) (f : α → γ) (c : γ) : ℕ :=
  ∑ a, if f a = c then w a else 0

def Balanced (w : α → ℕ) (f : α → γ) : Prop :=
  ∀ c d, colorSum w f c = colorSum w f d

theorem colorSum_le (w : α → ℕ) (f : α → γ) (c : γ) :
    colorSum w f c ≤ ∑ a, w a := by
  apply Finset.sum_le_sum
  intro a _
  split
  · exact le_rfl
  · exact Nat.zero_le _

def productWeight (u : α → ℕ) (w : β → ℕ) (p : α×β) : ℕ := u p.1*w p.2

def sliceColor (f : α×β → γ) (b : β) (a : α) : γ := f (a,b)

omit [DecidableEq β] in
theorem layer_sum (u : α → ℕ) (w : β → ℕ) (f : α×β → γ) (c : γ) :
    colorSum (productWeight u w) f c = ∑ b, w b * colorSum u (sliceColor f b) c := by
  classical
  unfold colorSum
  rw [← Finset.univ_product_univ,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold sliceColor productWeight
  split
  · exact Nat.mul_comm _ _
  · simp

/-- Equal weighted layer totals cannot hide a nonzero integral difference
in the top layer if every possible lower-layer tail is smaller than its weight. -/
theorem weighted_top_equal (w : β → ℕ) (a b : β → ℕ) (top : β) (U : ℕ)
    (ha : ∀ j, a j ≤ U) (hb : ∀ j, b j ≤ U)
    (hSmall : U*(∑ j ∈ (Finset.univ : Finset β).erase top, w j) < w top)
    (hEq : (∑ j, w j*a j) = ∑ j, w j*b j) :
    a top = b top := by
  let T := (Finset.univ : Finset β).erase top
  have hs (f : β → ℕ) (hf : ∀ j, f j ≤ U) : (∑ j ∈ T, w j*f j) < w top := by
    calc
      _ ≤ ∑ j ∈ T, w j*U := Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (hf j))
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
      _ < _ := hSmall
  have h₁ := hs a ha
  have h₂ := hs b hb
  have hA := Finset.sum_erase_add (Finset.univ : Finset β) (fun j => w j*a j) (Finset.mem_univ top)
  have hB := Finset.sum_erase_add (Finset.univ : Finset β) (fun j => w j*b j) (Finset.mem_univ top)
  change (∑ j ∈ T, w j*a j)+w top*a top = _ at hA
  change (∑ j ∈ T, w j*b j)+w top*b top = _ at hB
  rw [← hA,← hB] at hEq
  rcases lt_trichotomy (a top) (b top) with h|h|h
  · have hM := Nat.mul_le_mul_left (w top) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hM
    omega
  · exact h
  · have hM := Nat.mul_le_mul_left (w top) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hM
    omega

theorem top_layer_balanced (u : α → ℕ) (w : β → ℕ) (f : α×β → γ) (top : β)
    (hSmall : (∑ a, u a)*(∑ j ∈ (Finset.univ : Finset β).erase top, w j) < w top)
    (h : Balanced (productWeight u w) f) : Balanced u (sliceColor f top) := by
  intro c d
  apply weighted_top_equal w (fun b => colorSum u (sliceColor f b) c)
    (fun b => colorSum u (sliceColor f b) d) top (∑ a, u a)
    (fun b => colorSum_le u _ c) (fun b => colorSum_le u _ d) hSmall
  rw [← layer_sum,← layer_sum]
  exact h c d

theorem colorSum_relabel (u : α → ℕ) (f : α → γ) (e : γ ≃ γ) (c : γ) :
    colorSum u (fun a => e (f a)) c = colorSum u f (e.symm c) := by
  unfold colorSum
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.apply_eq_iff_eq_symm_apply]

omit [DecidableEq β] in
theorem balanced_layerwise (u : α → ℕ) (w : β → ℕ) (f : α → γ) (e : β → γ ≃ γ)
    (h : Balanced u f) : Balanced (productWeight u w) (fun p => e p.2 (f p.1)) := by
  intro c d
  rw [layer_sum,layer_sum]
  apply Finset.sum_congr rfl
  intro b _
  change w b * colorSum u (fun a => e b (f a)) c = w b * colorSum u (fun a => e b (f a)) d
  rw [colorSum_relabel,colorSum_relabel,h]

/-- Independent relabeling keeps all layers balanced and can separate two
designated items in different layers. -/
theorem separate_layers (u : α → ℕ) (w : β → ℕ) (f : α → γ)
    (a a' : α) (b b' : β) (hbb : b ≠ b') (j : γ) (hj : f a ≠ j)
    (h : Balanced u f) :
    ∃ F : α×β → γ, Balanced (productWeight u w) F ∧ F (a,b) ≠ F (a',b') := by
  let e : β → γ ≃ γ := fun i => if i = b' then Equiv.swap (f a') j else Equiv.refl γ
  refine ⟨fun p => e p.2 (f p.1), balanced_layerwise u w f e h,?_⟩
  simpa [e,hbb] using hj

end DivisorLayer

#print axioms DivisorLayer.layer_sum
#print axioms DivisorLayer.weighted_top_equal
#print axioms DivisorLayer.top_layer_balanced
#print axioms DivisorLayer.separate_layers

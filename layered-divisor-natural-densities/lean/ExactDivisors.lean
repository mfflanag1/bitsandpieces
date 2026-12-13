import AbstractLayer
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators
namespace DivisorLayer

abbrev Div (n : ℕ) := ↥n.divisors

def divWeight (n : ℕ) (d : Div n) : ℕ := d.val

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem sigma_eq_sum (n : ℕ) : sigma n = ∑ d : Div n, divWeight n d :=
  Finset.sum_subtype _ (fun _ => Iff.rfl) id

def oneDiv (n : ℕ) (hn : 0 < n) : Div n := ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩

def topDiv (n : ℕ) (hn : 0 < n) : Div n := ⟨n,Nat.mem_divisors_self n hn.ne'⟩

/-- The actual bijection on positive divisor sets, not just an equality of σ-values. -/
def divisorProduct (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q) :
    Div m × Div q ≃ Div (m*q) where
  toFun d := ⟨d.1.val*d.2.val,Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors d.1.property) (Nat.dvd_of_mem_divisors d.2.property),
      Nat.mul_ne_zero hm.ne' hq.ne'⟩⟩
  invFun d := (⟨Nat.gcd d.val m,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm.ne'⟩⟩,
    ⟨Nat.gcd d.val q,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩⟩)
  left_inv := by
    rintro ⟨a,b⟩
    have ha := Nat.dvd_of_mem_divisors a.property
    have hb := Nat.dvd_of_mem_divisors b.property
    apply Prod.ext <;> apply Subtype.ext
    · change (a.val*b.val).gcd m = a.val
      rw [mul_comm]
      exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.coprime_dvd_left hb hc.symm) ha
    · exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.coprime_dvd_left ha hc) hb
  right_inv := by
    intro d
    apply Subtype.ext
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (Nat.dvd_of_mem_divisors d.property)

theorem divisorProduct_one (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q) :
    divisorProduct m q hm hq hc (oneDiv m hm,oneDiv q hq) = oneDiv (m*q) (Nat.mul_pos hm hq) := by
  apply Subtype.ext
  exact mul_one 1

theorem divisorProduct_top (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q) :
    divisorProduct m q hm hq hc (topDiv m hm,topDiv q hq) = topDiv (m*q) (Nat.mul_pos hm hq) := rfl

theorem product_color_sum {γ : Type*} [DecidableEq γ] (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (hc : m.Coprime q) (f : Div (m*q) → γ) (c : γ) :
    colorSum (productWeight (divWeight m) (divWeight q))
      (fun t => f (divisorProduct m q hm hq hc t)) c = colorSum (divWeight (m*q)) f c := by
  unfold colorSum
  exact Fintype.sum_equiv (divisorProduct m q hm hq hc) _ _ (fun _ => rfl)

theorem sigma_tail_eq (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ (Finset.univ : Finset (Div q)).erase (topDiv q hq), divWeight q d) = sigma q-q := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Div q)) (divWeight q) (Finset.mem_univ (topDiv q hq))
  rw [← sigma_eq_sum] at h
  change _ + q = sigma q at h
  omega

def Layered (n k : ℕ) : Prop := 0 < n ∧ ∃ f : Div n → Fin k, Balanced (divWeight n) f

def Separated (n k : ℕ) : Prop :=
  ∃ hn : 0 < n, ∃ f : Div n → Fin k, Balanced (divWeight n) f ∧ f (oneDiv n hn) ≠ f (topDiv n hn)

theorem separated_layered {n k : ℕ} (h : Separated n k) : Layered n k := by
  obtain ⟨hn,f,hf,_⟩ := h
  exact ⟨hn,f,hf⟩

/-- A layered number descends to the exact m-divisor top layer when the
natural-integer coefficient separator holds. -/
theorem layered_descend (m q k : ℕ) (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q)
    (hSmall : sigma m*(sigma q-q) < q) (h : Layered (m*q) k) : Layered m k := by
  obtain ⟨_,f,hf⟩ := h
  let F := fun t => f (divisorProduct m q hm hq hc t)
  have hP : Balanced (productWeight (divWeight m) (divWeight q)) F := by
    intro c d
    rw [show colorSum (productWeight (divWeight m) (divWeight q)) F c = _ from
      product_color_sum m q hm hq hc f c,
      show colorSum (productWeight (divWeight m) (divWeight q)) F d = _ from
      product_color_sum m q hm hq hc f d]
    exact hf c d
  have hB := top_layer_balanced (divWeight m) (divWeight q) F (topDiv q hq) ?_ hP
  · exact ⟨hm,sliceColor F (topDiv q hq),hB⟩
  · rw [← sigma_eq_sum,sigma_tail_eq q hq]
    exact hSmall

/-- The upward direction including endpoint separation needs no small-tail assumption. -/
theorem layered_extend_separated (m q k : ℕ) (hq1 : 1 < q) (hk : 2 ≤ k)
    (hc : m.Coprime q) (h : Layered m k) : Separated (m*q) k := by
  obtain ⟨hm,f,hf⟩ := h
  have hq : 0 < q := Nat.zero_lt_one.trans hq1
  let e := divisorProduct m q hm hq hc
  have hne : oneDiv q hq ≠ topDiv q hq := by
    intro h
    have he : 1 = q := congrArg Subtype.val h
    omega
  let z₀ : Fin k := ⟨0,by omega⟩
  let z₁ : Fin k := ⟨1,by omega⟩
  have hz : z₀ ≠ z₁ := by
    intro he
    have hh : 0 = 1 := congrArg Fin.val he
    omega
  let c := if f (oneDiv m hm) = z₀ then z₁ else z₀
  have hfc : f (oneDiv m hm) ≠ c := by
    by_cases he : f (oneDiv m hm) = z₀
    · simpa [c,he] using hz
    · simp [c,he]
  obtain ⟨F,hF,hEnds⟩ := separate_layers (divWeight m) (divWeight q) f
    (oneDiv m hm) (topDiv m hm) (oneDiv q hq) (topDiv q hq) hne c hfc hf
  let f' := fun d => F (e.symm d)
  refine ⟨Nat.mul_pos hm hq,f',?_,?_⟩
  · intro a b
    rw [← product_color_sum m q hm hq hc f' a,← product_color_sum m q hm hq hc f' b]
    simpa only [f',← show e = divisorProduct m q hm hq hc from rfl,Equiv.symm_apply_apply] using hF a b
  · change F (e.symm _) ≠ F (e.symm _)
    have h1 := e.symm_apply_eq.mpr (divisorProduct_one m q hm hq hc).symm
    have h2 := e.symm_apply_eq.mpr (divisorProduct_top m q hm hq hc).symm
    rw [h1,h2]
    exact hEnds

theorem exact_separator (m q k : ℕ) (hm : 0 < m) (hq : 1 < q) (hk : 2 ≤ k) (hc : m.Coprime q)
    (hSmall : sigma m*(sigma q-q) < q) :
    (Layered m k ↔ Layered (m*q) k) ∧ (Layered (m*q) k ↔ Separated (m*q) k) := by
  have hdown := layered_descend m q k hm (Nat.zero_lt_one.trans hq) hc hSmall
  have hup := layered_extend_separated m q k hq hk hc
  exact ⟨⟨fun h => separated_layered (hup h),hdown⟩,⟨fun h => hup (hdown h),separated_layered⟩⟩


theorem self_le_sigma (q : ℕ) (hq : 0 < q) : q ≤ sigma q := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Div q)) (divWeight q) (Finset.mem_univ (topDiv q hq))
  rw [← sigma_eq_sum] at h
  change _ + q = sigma q at h
  omega

theorem separator_small_iff_rational (m q : ℕ) (hq : 0 < q) :
    ((sigma m : ℚ) * ((sigma q : ℚ)/(q : ℚ)-1) < 1) ↔
      sigma m*(sigma q-q) < q := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hEq : (sigma m : ℚ) * ((sigma q : ℚ)/(q : ℚ)-1) =
      ((sigma m*(sigma q-q) : ℕ) : ℚ)/(q : ℚ) := by
    rw [Nat.cast_mul,Nat.cast_sub (self_le_sigma q hq)]
    field_simp
  rw [hEq,div_lt_iff₀ hq',one_mul]
  norm_cast

theorem exact_separator_rational (m q k : ℕ) (hm : 0 < m) (hq : 1 < q) (hk : 2 ≤ k)
    (hc : m.Coprime q) (hSmall : (sigma m : ℚ) * ((sigma q : ℚ)/(q : ℚ)-1) < 1) :
    (Layered m k ↔ Layered (m*q) k) ∧ (Layered (m*q) k ↔ Separated (m*q) k) :=
  exact_separator m q k hm hq hk hc ((separator_small_iff_rational m q (Nat.zero_lt_one.trans hq)).mp hSmall)


/-- The balanced-color formulation does not admit empty classes for
positive n: every class occurs, since every divisor has positive weight. -/
theorem all_colors_used (n k : ℕ) (hn : 0 < n) (f : Div n → Fin k)
    (h : Balanced (divWeight n) f) : Function.Surjective f := by
  intro c
  by_contra! hz
  let d := oneDiv n hn
  have hZero : colorSum (divWeight n) f c = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [hz x]
  have hOne : 1 ≤ colorSum (divWeight n) f (f d) := by
    unfold colorSum
    have hLe := Finset.single_le_sum
      (s := (Finset.univ : Finset (Div n)))
      (f := fun x => if f x = f d then divWeight n x else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    simpa [d,oneDiv,divWeight] using hLe
  rw [h (f d) c,hZero] at hOne
  exact (by decide : ¬ 1 ≤ (0 : ℕ)) hOne

end DivisorLayer

#print axioms DivisorLayer.divisorProduct
#print axioms DivisorLayer.product_color_sum
#print axioms DivisorLayer.layered_descend
#print axioms DivisorLayer.layered_extend_separated
#print axioms DivisorLayer.exact_separator

#print axioms DivisorLayer.separator_small_iff_rational
#print axioms DivisorLayer.exact_separator_rational

#print axioms DivisorLayer.all_colors_used

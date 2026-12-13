import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace EarlierGCD

def Compatible (q a r b : ℕ) : Prop :=
  (Nat.gcd q r : ℤ) ∣ (a : ℤ) - b

theorem compatible_scale {d b q a r h : ℕ} (hd : 0 < d) :
    Compatible (d*q) (b+d*a) (d*r) (b+d*h) ↔ Compatible q a r h := by
  unfold Compatible
  rw [Nat.gcd_mul_left]
  push_cast
  rw [show (b : ℤ) + (d : ℤ)*a - ((b : ℤ) + (d : ℤ)*h) =
    (d : ℤ)*((a : ℤ)-h) by ring]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hd.ne')

theorem activation_scale {d b t q : ℕ} (_hd : 0 < d) (hb : b < d) :
    d*q ≤ b+d*t ↔ q ≤ t := by
  constructor
  · intro ht
    by_contra! ht'
    have ht'' := Nat.mul_le_mul_left d (Nat.succ_le_of_lt ht')
    rw [Nat.mul_succ] at ht''
    omega
  · intro ht
    exact (Nat.mul_le_mul_left d ht).trans (Nat.le_add_left ..)

theorem congruence_scale {d b t q a : ℕ} (hd : 0 < d) :
    (d*q : ℤ) ∣ (b+d*t : ℤ) - (b+d*a : ℤ) ↔ (q : ℤ) ∣ (t : ℤ)-a := by
  rw [show (b : ℤ)+(d : ℤ)*t-((b : ℤ)+(d : ℤ)*a) =
    (d : ℤ)*((t : ℤ)-a) by ring]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hd.ne')

noncomputable def earlierGCD (q a : ℕ → ℕ) (i : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range i).filter fun j => Compatible (q i) (a i) (q j) (a j) ∧
    1 < Nat.gcd (q i) (q j)).image fun j => Nat.gcd (q i) (q j)

theorem mem_earlierGCD {q a : ℕ → ℕ} {i g : ℕ} :
    g ∈ earlierGCD q a i ↔ ∃ j < i,
      Compatible (q i) (a i) (q j) (a j) ∧ 1 < g ∧ Nat.gcd (q i) (q j) = g := by
  classical
  simp only [earlierGCD,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨hj,hc,hg⟩,rfl⟩
    exact ⟨j,hj,hc,hg,rfl⟩
  · rintro ⟨j,hj,hc,hg,rfl⟩
    exact ⟨j,⟨hj,hc,hg⟩,rfl⟩

/-- Fixed-anchor contraction in the inherited order. It has no assumption on
the sizes of later gcds or on the numerical order of the moduli. -/
theorem earlierGCD_contract (q a m h e : ℕ → ℕ) (j d b K : ℕ)
    (hd : 1 < d) (he : StrictMono e)
    (hq : ∀ i, q (e i) = d*m i) (ha : ∀ i, a (e i) = b+d*h i)
    (hEarly : ∀ i, j < e i)
    (hCompat : ∀ i, Compatible (q (e i)) (a (e i)) (q j) (a j))
    (hAnchor : ∀ i, Nat.gcd (q (e i)) (q j) = d)
    (hBudget : ∀ i, (earlierGCD q a (e i)).card ≤ K) :
    ∀ i, (earlierGCD m h i).card + 1 ≤ K := by
  classical
  intro i
  have hd0 : 0 < d := Nat.zero_lt_one.trans hd
  let g : ℕ ↪ ℕ := ⟨fun x => d*x, fun _ _ hh => Nat.eq_of_mul_eq_mul_left hd0 hh⟩
  have hAnchorMem : d ∈ earlierGCD q a (e i) :=
    mem_earlierGCD.mpr ⟨j,hEarly i,hCompat i,hd,hAnchor i⟩
  have hAux : (earlierGCD m h i).map g ⊆ (earlierGCD q a (e i)).erase d := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k,hk,hc,hy1,hyg⟩ := mem_earlierGCD.mp hy
    apply Finset.mem_erase.mpr
    constructor
    · change d*y ≠ d
      have hh := Nat.mul_lt_mul_of_pos_left hy1 hd0
      simpa using hh.ne'
    · apply mem_earlierGCD.mpr
      refine ⟨e k,he hk,?_,?_,?_⟩
      · rw [hq i,hq k,ha i,ha k]
        exact (compatible_scale hd0).mpr hc
      · change 1 < d*y
        have hh := Nat.mul_lt_mul_of_pos_left hy1 hd0
        exact hd.trans (by simpa using hh)
      · change Nat.gcd (q (e i)) (q (e k)) = d*y
        rw [hq i,hq k,Nat.gcd_mul_left,hyg]
  have hCard := Finset.card_le_card hAux
  rw [Finset.card_map,Finset.card_erase_of_mem hAnchorMem] at hCard
  have hPos := Finset.card_pos.mpr ⟨_,hAnchorMem⟩
  specialize hBudget i
  omega


/-- The gcd predicate is exactly joint solvability of the two congruences, not
a proxy that could accidentally shrink the earlier-row spectrum. -/
theorem compatible_iff_joint {q a r b : ℕ} :
    Compatible q a r b ↔ ∃ n : ℕ, n ≡ a [MOD q] ∧ n ≡ b [MOD r] := by
  constructor
  · intro h
    have h' : b ≡ a [MOD Nat.gcd q r] := Nat.modEq_iff_dvd.mpr h
    exact ⟨_, (Nat.chineseRemainder' h'.symm).property⟩
  · rintro ⟨n,hna,hnb⟩
    exact Nat.modEq_iff_dvd.mp ((hnb.of_dvd (Nat.gcd_dvd_right q r)).symm.trans
      (hna.of_dvd (Nat.gcd_dvd_left q r)))

def Eligible (q a n : ℕ) : Prop := q ≤ n ∧ n ≡ a [MOD q]

theorem eligible_affine {d b t q a : ℕ} (hd : 0 < d) (hb : b < d) :
    Eligible (d*q) (b+d*a) (b+d*t) ↔ Eligible q a t := by
  unfold Eligible
  rw [activation_scale hd hb]
  simp only [Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_add]
  exact and_congr_right fun _ => congruence_scale (b:=b) (t:=a) (a:=t) (q:=q) hd

theorem normalized_quotient {d b a q : ℕ} (_hd : 0 < d) (h : b+d*a < d*q) :
    a < q := by
  by_contra! hc
  have hm := Nat.mul_le_mul_left d hc
  omega

end EarlierGCD

#print axioms EarlierGCD.earlierGCD_contract
#print axioms EarlierGCD.compatible_iff_joint
#print axioms EarlierGCD.eligible_affine
#print axioms EarlierGCD.normalized_quotient



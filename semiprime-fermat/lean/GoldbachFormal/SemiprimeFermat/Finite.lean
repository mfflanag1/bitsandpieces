import Mathlib.NumberTheory.FermatPsp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Counting semiprime Fermat pseudoprimes by the common divisor of the prime predecessors

We group the two prime divisors in the *same* factor set at each small gcd.
At a large gcd the map (g,u,v) ↦ (gu+1)(gv+1) gives a cover. -/

open Finset
namespace SemiprimeFermat

/-- Semiprime Fermat pseudoprimes up to X, including prime squares. -/
noncomputable def exceptional (B X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n =>
    n.FermatPsp B ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q

private theorem common_divisor {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (hB : 2 ≤ B)
    (hpass : (p*q).FermatPsp B) : p ∣ B ^ (p-1).gcd (q-1) - 1 := by
  have hcop := Nat.coprime_of_fermatPsp hpass (by omega)
  have hflt := Nat.ModEq.pow_card_sub_one_eq_one hp
    (hcop.coprime_dvd_left (dvd_mul_right p q)).symm
  have h₁ : p ∣ B^(p-1)-1 :=
    (Nat.probablePrime_iff_modEq _ (by omega)).2 hflt
  have h₂ : p ∣ B^(p*q-1)-1 := dvd_trans (dvd_mul_right p q) hpass.1
  have hp1 := hp.one_le
  have hq1 := hq.one_le
  have he : p*q-1 = (q-1)+q*(p-1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp [Nat.succ_mul, Nat.mul_succ, Nat.mul_comm]; omega
  have h := Nat.dvd_gcd h₁ h₂
  rw [Nat.pow_sub_one_gcd_pow_sub_one, he, Nat.gcd_add_mul_right_right] at h
  exact h

private theorem factor_count {B g : ℕ} (hB : 2 ≤ B) (hg : 0 < g) :
    (B^g-1).primeFactors.card ≤ g * Nat.clog 2 B := by
  let n := B^g-1
  have hn : 0 < n := by
    dsimp [n]
    have := Nat.one_lt_pow (Nat.ne_of_gt hg) (by omega : B > 1)
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ B^g := Nat.sub_le _ _
    _ ≤ (2 ^ Nat.clog 2 B)^g := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) _
    _ = 2 ^ (g * Nat.clog 2 B) := by rw [← pow_mul, Nat.mul_comm]

private def smallProducts (B g : ℕ) : Finset ℕ :=
  ((B^g-1).primeFactors.powersetCard 2).image fun s => ∏ p ∈ s, p

private def largeProducts (X g : ℕ) : Finset ℕ :=
  (Icc 1 X).biUnion fun u => (Icc 1 (X/(g^2*u))).image fun v => (g*u+1)*(g*v+1)

private def squares (X : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.sqrt X)).image fun p => p*p

private theorem small_card {B g : ℕ} (hB : 2 ≤ B) (hg : 0 < g) :
    (smallProducts B g).card ≤ (g * Nat.clog 2 B).choose 2 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose 2 (factor_count hB hg)

private theorem large_card (X g : ℕ) :
    (largeProducts X g).card ≤ ∑ u ∈ Icc 1 X, X/(g^2*u) := by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.card_image_le.trans
  simp


private theorem exceptional_subset (B X G : ℕ) (hB : 2 ≤ B) :
    exceptional B X ⊆ squares X ∪
      ((Icc 1 G).biUnion (smallProducts B) ∪ (Ioc G X).biUnion (largeProducts X)) := by
  classical
  intro n hn
  obtain ⟨hX, hpass, p, q, hp, hq, rfl⟩ := Finset.mem_filter.mp hn
  have hpX := (Finset.mem_Icc.mp hX).2
  have hpq : p ≤ p*q := Nat.le_mul_of_pos_right p hq.pos
  by_cases heq : p = q
  · subst q
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr hpX⟩, rfl⟩
  apply Finset.mem_union_right
  let g := (p-1).gcd (q-1)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hc : g ≤ G
  · apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨g, Finset.mem_Icc.mpr ⟨hg, hc⟩, ?_⟩
    have hm : B^g-1 ≠ 0 := by
      have h := Nat.one_lt_pow (Nat.ne_of_gt hg) (by omega : 1 < B)
      omega
    have hp' : p ∈ (B^g-1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, common_divisor hp hq hB hpass, hm⟩
    have hq' : q ∈ (B^g-1).primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hq, ?_, hm⟩
      simpa [g, Nat.gcd_comm] using common_divisor hq hp hB (mul_comm p q ▸ hpass)
    apply Finset.mem_image.mpr
    refine ⟨{p,q}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hp'
      · exact hq'
    · simp [heq]
    · simp [heq]
  · obtain ⟨u, hu⟩ : g ∣ p-1 := Nat.gcd_dvd_left _ _
    obtain ⟨v, hv⟩ : g ∣ q-1 := Nat.gcd_dvd_right _ _
    have hp' : g*u+1 = p := by omega
    have hq' : g*v+1 = q := by omega
    have hu' : 0 < u := by
      by_contra! h
      have hzero : u = 0 := by omega
      rw [hzero, Nat.mul_zero] at hp'
      omega
    have hv' : 0 < v := by
      by_contra! h
      have hzero : v = 0 := by omega
      rw [hzero, Nat.mul_zero] at hq'
      omega
    have hgX : g ≤ X := by have := Nat.le_mul_of_pos_right g hu'; omega
    have huX : u ≤ X := by have := Nat.le_mul_of_pos_left u hg; omega
    have hvX : v ≤ X/(g^2*u) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        v * (g^2*u) = (g*u)*(g*v) := by ring
        _ ≤ p*q := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := hpX
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_Ioc.mpr ⟨by omega, hgX⟩,
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu', huX⟩,
      Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv', hvX⟩, by rw [hp', hq']⟩⟩⟩

/-- Integer count preceding the harmonic tail estimate. -/
theorem exceptional_card_le_grid (X B G : ℕ) (hB : 2 ≤ B) :
    (exceptional B X).card ≤ Nat.sqrt X + (∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2) +
      ∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, X/(g^2*u) := by
  have hs : (squares X).card ≤ Nat.sqrt X := by
    exact Finset.card_image_le.trans (by simp)
  have hlo : ((Icc 1 G).biUnion (smallProducts B)).card ≤
      ∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g hg => small_card hB (mem_Icc.mp hg).1))
  have hhi : ((Ioc G X).biUnion (largeProducts X)).card ≤
      ∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, X/(g^2*u) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g _ => large_card X g))
  have h := Finset.card_le_card (exceptional_subset B X G hB)
  have h₁ := @Finset.card_union_le ℕ _ (squares X)
    ((Icc 1 G).biUnion (smallProducts B) ∪ (Ioc G X).biUnion (largeProducts X))
  have h₂ := @Finset.card_union_le ℕ _ ((Icc 1 G).biUnion (smallProducts B))
    ((Ioc G X).biUnion (largeProducts X))
  omega

end SemiprimeFermat

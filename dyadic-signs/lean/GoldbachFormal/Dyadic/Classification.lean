import GoldbachFormal.Dyadic.Models
import GoldbachFormal.Dyadic.Transport

namespace DyadicSign

/-- The value at 3 selects the same model for every odd input. -/
def signModel (h : ℕ → ℤ) : ℕ → ℤ := if h 3 = 1 then fun _ => 1 else chi8

theorem model_sign (h : ℕ → ℤ) : OddSign (signModel h) := by
  unfold signModel
  split <;> first | exact (admissible_one 3).toOddSign | exact oddSign_chi8

private theorem model_period (h : ℕ → ℤ) (n : ℕ) : signModel h (n+8) = signModel h n := by
  unfold signModel
  split
  · rfl
  · simp [chi8_eq, Nat.add_mod]

/-- The induction hypothesis extends multiplicatively from primes to all odd inputs below the cutoff. -/
theorem agree_from_primes {h g : ℕ → ℤ} (H : OddSign h) (G : OddSign g) {P : ℕ}
    (primes : ∀ p ≤ P, p.Prime → Odd p → h p = g p) :
    ∀ n ≤ P, Odd n → h n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn odd
    by_cases one : n = 1
    · simp [one, H.one, G.one]
    by_cases hp : n.Prime
    · exact primes n hn hp odd
    obtain ⟨p,pp,m,e⟩ := Nat.exists_prime_and_dvd one
    have pm : Odd p ∧ Odd m := Nat.odd_mul.mp (e ▸ odd)
    have hpos := odd.pos
    have hm : m < n := by
      have := Nat.mul_le_mul_right m pp.two_le
      have := pm.2.pos
      omega
    rw [e, H.mul _ _ pm.1 pm.2, G.mul _ _ pm.1 pm.2,
      primes p ((Nat.le_of_dvd hpos ⟨m,e⟩).trans hn) pp pm.1, ih m hm (hm.le.trans hn) pm.2]

/-- At one exponent, the predecessor identities suffice to classify every odd number
through the cutoff, including composite inputs. -/
theorem classification_of_relations {k P : ℕ} {h : ℕ → ℤ} (hk : 3 ≤ k) (H : Admissible k h)
    (rows : ∀ p ≤ P, 11 ≤ p → p.Prime → h p = h (p-8)) :
    ∀ n ≤ P, Odd n → h n = signModel h n := by
  apply agree_from_primes H.toOddSign (model_sign h)
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro bound pp odd
    by_cases big : 11 ≤ p
    · have hsm : p-8 < p := by omega
      have eq := agree_from_primes H.toOddSign (model_sign h) (P:=p-8)
        (fun q hq => ih q (by omega) (by omega)) (p-8) le_rfl
        (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega))
      have period := model_period h (p-8)
      rw [Nat.sub_add_cancel (by omega : 8 ≤ p)] at period
      exact (rows p bound big pp).trans (eq.trans period.symm)
    · obtain ⟨s7,s5⟩ := uniform_core hk H
      have sp := H.sign 3 (by decide)
      have small : p = 3 ∨ p = 5 ∨ p = 7 := by
        have : p < 11 := by omega
        interval_cases p <;> norm_num at *
      rcases small with rfl|rfl|rfl <;> rcases sp with e|e <;> norm_num [signModel, chi8_eq,e,s5,s7]

def BadRelation (p k : ℕ) : Prop := 3 ≤ k ∧ ∃ h, Admissible k h ∧ h p ≠ h (p-8)

/-- Every exceptional exponent has a bad prime predecessor relation at or below the cutoff. -/
theorem bad_prime_witness {k P : ℕ} (hk : 3 ≤ k) {h : ℕ → ℤ} (H : Admissible k h)
    {n : ℕ} (hn : n ≤ P) (odd : Odd n) (bad : h n ≠ signModel h n) :
    ∃ p ≤ P, 11 ≤ p ∧ p.Prime ∧ BadRelation p k := by
  by_contra! none
  apply bad
  exact classification_of_relations hk H (fun p hp big pp => by
    by_contra neq
    exact none p hp big pp ⟨hk,h,H,neq⟩) n hn odd

/-- Consecutive reflection identities remove the highest binary digit. -/
theorem remove_high_bit {h : ℕ → ℤ} {j a : ℕ}
    (hj : 3 ≤ j) (H : Admissible j h) (H' : Admissible (j+1) h)
    (odd : Odd a) (hlt : a < 2^j) : h (2^j+a) = h a := by
  have even : Even (2^j) := (Nat.even_pow' (by omega)).mpr even_two
  have hsum := H'.refl (2^j+a) (even.add_odd odd) (by rw [pow_succ]; omega)
  rw [pow_succ, show 2^j*2-(2^j+a) = 2^j-a by omega] at hsum
  exact hsum.trans (H.refl a odd hlt).symm

/-- A complete consecutive block of exponents classifies the entire corresponding dyadic interval. -/
theorem classification_on_block {h : ℕ → ℤ} {r : ℕ} (hr : 3 ≤ r)
    (block : ∀ j, 3 ≤ j → j ≤ r → Admissible j h) :
    ∀ n < 2^r, Odd n → h n = signModel h n := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro n hn odd
    exact classification_of_relations (P:=7) le_rfl (block 3 le_rfl le_rfl)
      (fun p hp big _ => by omega) n (by norm_num at hn; omega) odd
  | succ r hr ih =>
    intro n hn odd
    have prev := ih (fun j hj hle => block j hj (by omega))
    by_cases small : n < 2^r
    · exact prev n small odd
    let a := n-2^r
    have sum : 2^r+a=n := by dsimp [a]; omega
    have al : a < 2^r := by rw [pow_succ] at hn; omega
    obtain ⟨t,ht⟩ := two_pow_eq_eight_mul hr
    have ao : Odd a := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
    have id := remove_high_bit hr (block r hr (by omega)) (block (r+1) (by omega) le_rfl) ao al
    rw [sum] at id
    have period : signModel h n = signModel h a := by
      unfold signModel
      split
      · rfl
      · rw [chi8_eq, chi8_eq]
        have h2 : n % 2 = a % 2 := by omega
        have h8 : n % 8 = a % 8 := by omega
        rw [h2,h8]
    exact id.trans ((prev a al ao).trans period.symm)

/-- A nonmodel sign misses a whole progression of exponents. Its first obstruction
can be sought among exponents up to any r with a disagreement below 2^r. -/
theorem forbidden_progression {h : ℕ → ℤ} {n r : ℕ} (hr : 3 ≤ r)
    (hn : n < 2^r) (odd : Odd n) (bad : h n ≠ signModel h n) :
    ∃ j, 3 ≤ j ∧ j ≤ r ∧ ∀ k, 3 ≤ k → j-2 ∣ k-2 → ¬ Admissible k h := by
  have missing : ¬ ∀ j, 3 ≤ j → j ≤ r → Admissible j h :=
    fun all => bad (classification_on_block hr all n hn odd)
  push Not at missing
  obtain ⟨j,hj,hjr,fail⟩ := missing
  exact ⟨j,hj,hjr,fun k hk hd H => fail (admissible_of_dvd hj hk hd H)⟩

end DyadicSign

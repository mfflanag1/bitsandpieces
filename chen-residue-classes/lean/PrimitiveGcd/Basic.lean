import Mathlib

/-!
# The minimum common divisor `D_k` of shifted prime powers

Source: `campaigns/paired-markers-2026-11-19/PRIMITIVE_CHEN.md`, lines 1-25.
For a positive even integer `k`,
  `D_k = 2^(v_2(k)+2) * ∏_{ℓ odd prime, (ℓ-1) ∣ k} ℓ^(1+v_ℓ(k))`.

We prove:
* `D_dvd_pow_sub_one_of_coprime`: `D k ∣ u^k - 1` for every `u` coprime to `D k`;
* `D_dvd_gcd`: `D k ∣ gcd (u^k-1) (v^k-1)` for primes `u, v > k+1`;
* `D_two`, `D_four`, `D_six`: `D 2 = 24`, `D 4 = 240`, `D 6 = 504`;
* `exists_unit_pow_ne_one`: local exactness, i.e. for every prime `ℓ` there is a unit
  modulo `ℓ^(v_ℓ(D k)+1)` that is not a `k`-th root of one.
-/

namespace PrimitiveGcd

open Finset

/-- Odd primes `ℓ ≤ k+1` with `(ℓ-1) ∣ k`. For `k > 0` this is every odd prime
with `(ℓ-1) ∣ k` (see `mem_oddSupp`). -/
def oddSupp (k : ℕ) : Finset ℕ :=
  (range (k + 2)).filter (fun ℓ => ℓ.Prime ∧ ℓ ≠ 2 ∧ (ℓ - 1) ∣ k)

/-- The odd part `∏_{ℓ odd prime, (ℓ-1) ∣ k} ℓ^(1+v_ℓ(k))`. -/
def oddPart (k : ℕ) : ℕ := ∏ ℓ ∈ oddSupp k, ℓ ^ (1 + padicValNat ℓ k)

/-- `D_k = 2^(v_2(k)+2) * oddPart k`. -/
def D (k : ℕ) : ℕ := 2 ^ (padicValNat 2 k + 2) * oddPart k

theorem mem_oddSupp {k ℓ : ℕ} (hk : 0 < k) :
    ℓ ∈ oddSupp k ↔ ℓ.Prime ∧ ℓ ≠ 2 ∧ (ℓ - 1) ∣ k := by
  unfold oddSupp
  simp only [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨hp, h2, hd⟩
    refine ⟨?_, hp, h2, hd⟩
    have := Nat.le_of_dvd hk hd
    omega

lemma prime_of_mem_oddSupp {k ℓ : ℕ} (h : ℓ ∈ oddSupp k) : ℓ.Prime := by
  simp only [oddSupp, mem_filter] at h
  exact h.2.1

lemma prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) (hd : ∀ a ∈ s, f a ∣ m) :
    ∏ a ∈ s, f a ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.prod_right fun b hb =>
        hc a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    · exact hd a (mem_insert_self a s)
    · exact ih (fun x hx y hy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
        (fun x hx => hd x (mem_insert_of_mem hx))

/-- Local divisibility at an odd prime `ℓ` with `(ℓ-1) ∣ k`. -/
lemma odd_local {k u ℓ : ℕ} (hℓ : ℓ.Prime) (hd : (ℓ - 1) ∣ k)
    (hu : Nat.Coprime u ℓ) : ℓ ^ (1 + padicValNat ℓ k) ∣ u ^ k - 1 := by
  haveI := Fact.mk hℓ
  have hcop : Nat.Coprime u (ℓ ^ (1 + padicValNat ℓ k)) := Nat.Coprime.pow_right _ hu
  have hℓ1 : Nat.Coprime ℓ (ℓ - 1) := by
    have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.one_lt; omega
    rw [h1]
    simp
  have htot : (ℓ ^ (1 + padicValNat ℓ k)).totient ∣ k := by
    rw [Nat.totient_prime_pow hℓ (by omega), Nat.add_sub_cancel_left]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ hℓ1)
      pow_padicValNat_dvd hd
  obtain ⟨c, hc⟩ := htot
  have hmod : u ^ k ≡ 1 [MOD ℓ ^ (1 + padicValNat ℓ k)] := by
    have hk' : u ^ k = (u ^ (ℓ ^ (1 + padicValNat ℓ k)).totient) ^ c := by
      rw [← pow_mul, ← hc]
    rw [hk']
    simpa using (Nat.ModEq.pow_totient hcop).pow c
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hu
    exact hℓ.one_lt.ne' hu
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hu0))).mp hmod.symm

/-- Local divisibility at `2`. -/
lemma two_local {k u : ℕ} (hk : 0 < k) (hke : Even k) (hu : Odd u) :
    2 ^ (padicValNat 2 k + 2) ∣ u ^ k - 1 := by
  rcases Nat.lt_or_ge 1 u with h1 | h1
  · have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
    have key := padicValNat.pow_two_sub_pow (x := u) (y := 1) h1
      (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hk.ne' hke
    simp only [one_pow] at key
    have hne1 : u - 1 ≠ 0 := by omega
    have hne2 : u + 1 ≠ 0 := by omega
    have a1 : 1 ≤ padicValNat 2 (u - 1) :=
      one_le_padicValNat_of_dvd hne1 (Nat.dvd_of_mod_eq_zero (by omega))
    have a2 : 1 ≤ padicValNat 2 (u + 1) :=
      one_le_padicValNat_of_dvd hne2 (Nat.dvd_of_mod_eq_zero (by omega))
    have h3 : 3 ≤ padicValNat 2 (u + 1) + padicValNat 2 (u - 1) := by
      rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h | h
      · have : 2 ≤ padicValNat 2 (u - 1) :=
          (padicValNat_dvd_iff_le hne1).mp (Nat.dvd_of_mod_eq_zero (by omega))
        omega
      · have : 2 ≤ padicValNat 2 (u + 1) :=
          (padicValNat_dvd_iff_le hne2).mp (Nat.dvd_of_mod_eq_zero (by omega))
        omega
    have hne : u ^ k - 1 ≠ 0 := by
      have := Nat.one_lt_pow hk.ne' h1
      omega
    rw [padicValNat_dvd_iff_le hne]
    omega
  · have : u = 1 := by obtain ⟨m, rfl⟩ := hu; omega
    subst this
    simp

lemma coprime_two_oddPart (k : ℕ) (a : ℕ) : Nat.Coprime (2 ^ a) (oddPart k) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_right
  intro ℓ hℓ
  have hp := prime_of_mem_oddSupp hℓ
  have h2 : ℓ ≠ 2 := by simp only [oddSupp, mem_filter] at hℓ; exact hℓ.2.2.1
  exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2))

/-- **Divisibility.** For positive even `k`, every `u` coprime to `D k` satisfies
`D k ∣ u^k - 1`. -/
theorem D_dvd_pow_sub_one_of_coprime {k u : ℕ} (hk : 0 < k) (hke : Even k)
    (hu : Nat.Coprime u (D k)) : D k ∣ u ^ k - 1 := by
  have hodd : Odd u := by
    have : Nat.Coprime u 2 :=
      Nat.Coprime.coprime_dvd_right
        ((dvd_pow_self 2 (by omega : padicValNat 2 k + 2 ≠ 0)).trans (dvd_mul_right _ _)) hu
    exact Nat.coprime_two_right.mp this
  have hℓ : ∀ ℓ ∈ oddSupp k, Nat.Coprime u ℓ := fun ℓ h =>
    Nat.Coprime.coprime_dvd_right
      ((dvd_pow_self ℓ (by omega : 1 + padicValNat ℓ k ≠ 0)).trans
        ((dvd_prod_of_mem (fun ℓ => ℓ ^ (1 + padicValNat ℓ k)) h).trans
          (show oddPart k ∣ D k from dvd_mul_left _ _))) hu
  unfold D
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_two_oddPart k _)
  · exact two_local hk hke hodd
  · apply prod_dvd_of_pairwise_coprime
    · intro a ha b hb hab
      exact Nat.coprime_pow_primes _ _ (prime_of_mem_oddSupp ha) (prime_of_mem_oddSupp hb) hab
    · intro ℓ h
      obtain ⟨hp, -, hd⟩ := (mem_oddSupp hk).mp h
      exact odd_local hp hd (hℓ ℓ h)

/-- A prime `u > k+1` is coprime to `D k`. -/
theorem coprime_D_of_prime {k u : ℕ} (hk : 0 < k) (hu : u.Prime) (huk : k + 1 < u) :
    Nat.Coprime u (D k) := by
  unfold D oddPart
  apply Nat.Coprime.mul_right
  · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hu Nat.prime_two).mpr (by omega))
  · apply Nat.Coprime.prod_right
    intro ℓ hℓ
    simp only [oddSupp, mem_filter, mem_range] at hℓ
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hu hℓ.2.1).mpr (by omega))

theorem D_dvd_pow_sub_one {k u : ℕ} (hk : 0 < k) (hke : Even k) (hu : u.Prime)
    (huk : k + 1 < u) : D k ∣ u ^ k - 1 :=
  D_dvd_pow_sub_one_of_coprime hk hke (coprime_D_of_prime hk hu huk)

/-- **Common divisor.** For positive even `k` and primes `u, v > k+1`,
`D k ∣ gcd (u^k - 1) (v^k - 1)`. -/
theorem D_dvd_gcd {k u v : ℕ} (hk : 0 < k) (hke : Even k) (hu : u.Prime) (hv : v.Prime)
    (huk : k + 1 < u) (hvk : k + 1 < v) : D k ∣ Nat.gcd (u ^ k - 1) (v ^ k - 1) :=
  Nat.dvd_gcd (D_dvd_pow_sub_one hk hke hu huk) (D_dvd_pow_sub_one hk hke hv hvk)

/-! ### Sanity values -/

theorem D_two : D 2 = 24 := by
  have hS : oddSupp 2 = {3} := by decide
  have h22 : padicValNat 2 2 = 1 := padicValNat_self
  have h32 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  simp [D, oddPart, hS, h32]

theorem D_four : D 4 = 240 := by
  have hS : oddSupp 4 = {3, 5} := by decide
  have h24 : padicValNat 2 4 = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, padicValNat.prime_pow]
  have h34 : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h54 : padicValNat 5 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  simp [D, oddPart, hS, h24, h34, h54]

theorem D_six : D 6 = 504 := by
  have hS : oddSupp 6 = {3, 7} := by decide
  have h26 : padicValNat 2 6 = 1 := by
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have h36 : padicValNat 3 6 = 1 := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  have h76 : padicValNat 7 6 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  simp [D, oddPart, hS, h26, h36, h76]

/-! ### Local exactness -/

lemma padicValNat_prod_prime_pow {p : ℕ} [hp : Fact p.Prime] (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    padicValNat p (∏ q ∈ S, q ^ e q) = if p ∈ S then e p else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have haP := hS a (mem_insert_self a S)
    rw [prod_insert ha, padicValNat.mul (pow_ne_zero _ haP.ne_zero)
      (prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS' q hq).ne_zero), ih hS',
      padicValNat.pow]
    by_cases hpa : p = a
    · subst hpa
      simp [ha, padicValNat_self]
    · have : padicValNat p a = 0 := padicValNat.eq_zero_of_not_dvd fun h =>
        hpa ((Nat.prime_dvd_prime_iff_eq hp.out haP).mp h)
      simp [this, hpa]

lemma oddPart_ne_zero (k : ℕ) : oddPart k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hq => pow_ne_zero _ (prime_of_mem_oddSupp hq).ne_zero

/-- `v_ℓ(D k)` for a prime `ℓ`. -/
theorem padicValNat_D {k ℓ : ℕ} (hℓ : ℓ.Prime) :
    padicValNat ℓ (D k) =
      if ℓ = 2 then padicValNat 2 k + 2
      else if ℓ ∈ oddSupp k then 1 + padicValNat ℓ k else 0 := by
  haveI := Fact.mk hℓ
  unfold D
  rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) (oddPart_ne_zero k), padicValNat.pow,
    oddPart, padicValNat_prod_prime_pow _ (fun q => 1 + padicValNat q k)
      (fun q hq => prime_of_mem_oddSupp hq)]
  by_cases h2 : ℓ = 2
  · subst h2
    have : (2 : ℕ) ∉ oddSupp k := by
      simp [oddSupp]
    simp [this]
  · have : padicValNat ℓ 2 = 0 := padicValNat.eq_zero_of_not_dvd fun h =>
      h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h)
    simp [this, h2]

/-- **Local exactness.** For positive even `k` and every prime `ℓ`, some unit modulo
`ℓ^(v_ℓ(D k)+1)` is not a `k`-th root of one. -/
theorem exists_unit_pow_ne_one {k ℓ : ℕ} (hk : 0 < k) (hke : Even k) (hℓ : ℓ.Prime) :
    ∃ g : (ZMod (ℓ ^ (padicValNat ℓ (D k) + 1)))ˣ, g ^ k ≠ 1 := by
  haveI := Fact.mk hℓ
  rw [padicValNat_D hℓ]
  by_cases h2 : ℓ = 2
  · subst h2
    rw [if_pos rfl]
    have hc : Nat.Coprime 3 (2 ^ (padicValNat 2 k + 2 + 1)) :=
      Nat.Coprime.pow_right _ (by decide)
    refine ⟨ZMod.unitOfCoprime 3 hc, fun h => ?_⟩
    have h' := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h'
    have h'' : ((3 ^ k : ℕ) : ZMod (2 ^ (padicValNat 2 k + 2 + 1))) = ((1 : ℕ) : ZMod _) := by
      push_cast; exact h'
    rw [ZMod.natCast_eq_natCast_iff] at h''
    have hdvd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h''.symm
    have key := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by decide)
      (by decide) hk.ne' hke
    have h4 : padicValNat 2 (3 + 1) = 2 := by
      have : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, padicValNat.prime_pow]
    have h31 : padicValNat 2 (3 - 1) = 1 := padicValNat_self
    simp only [one_pow, h4, h31] at key
    have hne : 3 ^ k - 1 ≠ 0 := by
      have := Nat.one_lt_pow hk.ne' (by norm_num : 1 < 3)
      omega
    have := (padicValNat_dvd_iff_le hne).mp hdvd
    omega
  · rw [if_neg h2]
    haveI := ZMod.isCyclic_units_of_prime_pow ℓ hℓ h2
    set e := (if ℓ ∈ oddSupp k then 1 + padicValNat ℓ k else 0) with he
    haveI : NeZero (ℓ ^ (e + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (ℓ ^ (e + 1)))ˣ)
    refine ⟨g, fun h => ?_⟩
    have hord : orderOf g = ℓ ^ e * (ℓ - 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ (by omega), Nat.add_sub_cancel]
    have hdvd : ℓ ^ e * (ℓ - 1) ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one h
    by_cases hm : ℓ ∈ oddSupp k
    · rw [he, if_pos hm] at hdvd
      have : ℓ ^ (padicValNat ℓ k + 1) ∣ k := by
        rw [add_comm]; exact (dvd_mul_right _ _).trans hdvd
      exact pow_succ_padicValNat_not_dvd hk.ne' this
    · rw [he, if_neg hm, pow_zero, one_mul] at hdvd
      exact hm ((mem_oddSupp hk).mpr ⟨hℓ, h2, hdvd⟩)

end PrimitiveGcd

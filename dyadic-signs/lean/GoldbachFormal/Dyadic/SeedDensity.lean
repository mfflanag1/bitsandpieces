import GoldbachFormal.Dyadic.Classification
import GoldbachFormal.Dyadic.DensityCounting

namespace DyadicSign

open Filter Finset
open scoped Topology Classical BigOperators

/-- A prime seed is a prime index at which the required predecessor identity holds. -/
def PrimeSeed (p ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ∀ h, Admissible (ℓ+2) h → h p = h (p-8)

/-- Divergence of reciprocal prime seeds, in finite-subsum form. -/
def RichSeeds (p : ℕ) : Prop := ∀ B : ℝ, ∃ S : Finset ℕ,
  (∀ ℓ ∈ S, PrimeSeed p ℓ) ∧ B ≤ ∑ ℓ ∈ S, (ℓ : ℝ)⁻¹

theorem avoids_prime_seed {p k ℓ : ℕ} (bad : BadRelation p k) (seed : PrimeSeed p ℓ) :
    ¬ ℓ ∣ k-2 := by
  obtain ⟨hk,h,H,neq⟩ := bad
  intro hd
  apply neq
  exact seed.2 h (admissible_of_dvd (by have := seed.1.two_le; omega) hk (by simpa using hd) H)

private theorem periodic_seed_bound (S : Finset ℕ) (hs : ∀ ℓ ∈ S, ℓ.Prime) :
    HasNaturalDensity (fun n => (∏ ℓ ∈ S, ℓ).Coprime n) (∏ ℓ ∈ S, (1-(ℓ:ℝ)⁻¹)) := by
  let Q := ∏ ℓ ∈ S, ℓ
  have hQ : 0 < Q := prod_pos (fun ℓ hℓ => (hs ℓ hℓ).pos)
  have factors : Q.primeFactors = S := by
    ext ℓ
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, _⟩
      obtain ⟨j,hj,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hs j hj)).mp hdiv]
    · intro h
      exact ⟨hs ℓ h, Finset.dvd_prod_of_mem (fun x : ℕ => x) h, hQ.ne'⟩
  have eqrat := Nat.totient_eq_mul_prod_factors Q
  rw [factors] at eqrat
  have eqreal := congrArg (fun x : ℚ => (x : ℝ)) eqrat
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] at eqreal
  letI : DecidablePred Q.Coprime := fun n => Classical.propDecidable _
  have cnt : Nat.count Q.Coprime Q = Q.totient := by
    rw [Nat.count_eq_card_filter_range, Nat.totient]
    congr 1
    ext i; simp
  have dens := density_periodic hQ (Nat.periodic_coprime Q)
  rw [cnt, eqreal, mul_div_cancel_left₀ _ (by exact_mod_cast hQ.ne' : (Q:ℝ) ≠ 0)] at dens
  exact dens

/-- An unbounded reciprocal sum already gives the qualitative one-prime density theorem. -/
theorem relation_density_zero {p : ℕ} (rich : RichSeeds p) :
    HasNaturalDensity (BadRelation p) 0 := by
  apply (density_translate 2).mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,hs,hlarge⟩ := rich (-Real.log (ε/2))
  let Q := ∏ ℓ ∈ S, ℓ
  have cover (n : ℕ) (hn : BadRelation p (n+2)) : Q.Coprime n := by
    apply Nat.coprime_prod_left_iff.mpr
    intro ℓ hℓ
    exact (hs ℓ hℓ).1.coprime_iff_not_dvd.mpr (by simpa using avoids_prime_seed hn (hs ℓ hℓ))
  have prod_bound : (∏ ℓ ∈ S, (1-(ℓ:ℝ)⁻¹)) ≤ Real.exp (-(∑ ℓ ∈ S, (ℓ:ℝ)⁻¹)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro ℓ hℓ
      have h2 : (2:ℝ) ≤ ℓ := by exact_mod_cast (hs ℓ hℓ).1.two_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    · intro ℓ _
      linarith [Real.add_one_le_exp (-(ℓ:ℝ)⁻¹)]
  have exp_bound : Real.exp (-(∑ ℓ ∈ S, (ℓ:ℝ)⁻¹)) ≤ ε/2 := by
    rw [← Real.exp_log (half_pos hε)]
    exact Real.exp_le_exp.mpr (by linarith)
  have lim := periodic_seed_bound S (fun ℓ hℓ => (hs ℓ hℓ).1)
  have small := lim.eventually (gt_mem_nhds (lt_of_le_of_lt (prod_bound.trans exp_bound) (half_lt_self hε)))
  filter_upwards [small] with n hn
  letI : DecidablePred Q.Coprime := fun n => Classical.propDecidable _
  have le := Nat.count_mono_left (n:=n) (fun i _ => cover i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)) hn

private noncomputable def freq (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (@Nat.count P (fun _ => Classical.propDecidable _) N : ℝ) / N

private theorem freq_le {P R : ℕ → Prop} (incl : ∀ k, P k → R k) (N : ℕ) :
    freq P N ≤ freq R N := by
  unfold freq
  gcongr
  exact incl _

private theorem zero_subset {P R : ℕ → Prop} (incl : ∀ k, P k → R k)
    (lim : HasNaturalDensity R 0) : HasNaturalDensity P 0 :=
  squeeze_zero (fun n => by dsimp [freq]; positivity : ∀ n, 0 ≤ freq P n)
    (freq_le incl) lim

private theorem zero_union {P R : ℕ → Prop} (hp : HasNaturalDensity P 0) (hr : HasNaturalDensity R 0) :
    HasNaturalDensity (fun k => P k ∨ R k) 0 := by
  let U := fun k => P k ∨ R k
  letI : DecidablePred U := fun _ => Classical.propDecidable _
  have cnt (n : ℕ) : Nat.count U n ≤ Nat.count P n + Nat.count R n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.count_succ U, Nat.count_succ P, Nat.count_succ R]
      by_cases a : P n <;> by_cases b : R n <;> simp [U,a,b] at ih ⊢ <;> omega
  have bound (n : ℕ) : freq U n ≤ freq P n + freq R n := by
    unfold freq
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cnt n) (by positivity)
  apply squeeze_zero (fun n => by dsimp [freq]; positivity : ∀ n, 0 ≤ freq U n) bound
  simpa only [freq,add_zero] using hp.add hr

/-- The exceptional set is uniform over all signs, even signs chosen separately for each k. -/
def BadCutoff (P k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ h, Admissible k h ∧ ∃ n ≤ P, Odd n ∧ h n ≠ signModel h n

theorem cutoff_density_zero {P : ℕ} (rich : ∀ p ≤ P, 11 ≤ p → p.Prime → RichSeeds p) :
    HasNaturalDensity (BadCutoff P) 0 := by
  let E := fun m k => ∃ p ≤ m, 11 ≤ p ∧ p.Prime ∧ BadRelation p k
  have lim (m : ℕ) (hm : m ≤ P) : HasNaturalDensity (E m) 0 := by
    induction m with
    | zero =>
      apply zero_subset (R:=fun _ => False)
      · rintro k ⟨p,h,big,_⟩; omega
      · letI : DecidablePred (fun _ : ℕ => False) := fun _ => Classical.propDecidable _
        have hc : @Nat.count (fun _ => False) (fun _ => Classical.propDecidable _) 1 = 0 :=
          by rw [Subsingleton.elim (fun _ : ℕ => Classical.propDecidable False)
                    (fun _ : ℕ => inferInstanceAs (Decidable False))]; decide
        simpa only [hc, Nat.cast_zero, zero_div] using
          density_periodic (T:=1) (by decide) (p:=fun _ => False) (fun _ => rfl)
    | succ m ih =>
      have prev := ih (by omega)
      by_cases added : 11 ≤ m+1 ∧ (m+1).Prime
      · apply zero_subset (R:=fun k => E m k ∨ BadRelation (m+1) k) _ (zero_union prev
          (relation_density_zero (rich _ hm added.1 added.2)))
        rintro k ⟨p,h,big,pp,rel⟩
        by_cases he : p = m+1
        · exact Or.inr (he ▸ rel)
        · exact Or.inl ⟨p,by omega,big,pp,rel⟩
      · apply zero_subset _ prev
        rintro k ⟨p,h,big,pp,rel⟩
        have neq : p ≠ m+1 := fun eq => added (eq ▸ And.intro big pp)
        exact ⟨p,by omega,big,pp,rel⟩
  apply zero_subset _ (lim P le_rfl)
  rintro k ⟨hk,h,H,n,b,odd,bad⟩
  exact bad_prime_witness hk H b odd bad

def FitsModel (h : ℕ → ℤ) : Prop := ∀ n, Odd n → h n = signModel h n

private theorem admissible_model {h : ℕ → ℤ} (H : OddSign h) (fits : FitsModel h) {k : ℕ}
    (hk : 3 ≤ k) : Admissible k h := by
  have model : Admissible k (signModel h) := by
    unfold signModel
    split <;> first | exact admissible_one k | exact admissible_chi8 hk
  refine ⟨H,fun n hn hl => ?_⟩
  have hd := Nat.Even.sub_odd hl.le ((Nat.even_pow' (by omega : k ≠ 0)).mpr even_two) hn
  rw [fits n hn, fits _ hd]
  exact model.refl _ hn hl

/-- With divergent prime seeds for each prime, a nonmodel fixed sign is admissible on a density-zero set. -/
theorem fixed_sign_density_zero (rich : ∀ p, 11 ≤ p → p.Prime → RichSeeds p)
    {h : ℕ → ℤ} (bad : ¬ FitsModel h) : HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0 := by
  unfold FitsModel at bad
  push Not at bad
  obtain ⟨n,odd,neq⟩ := bad
  apply zero_subset _ (cutoff_density_zero (P:=n) (fun p _ => rich p))
  rintro k ⟨hk,H⟩
  exact ⟨hk,h,H,n,le_rfl,odd,neq⟩

/-- Upper natural density one, expressed by arbitrarily large cutoffs of proportion above 1-ε. -/
def UpperDensityOne (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, 1-ε < (@Nat.count P (fun _ => Classical.propDecidable _) N : ℝ)/N

private theorem model_density {h : ℕ → ℤ} (H : OddSign h) (fits : FitsModel h) :
    HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 1 := by
  apply (density_translate 3).mp
  have he : (fun n => 3 ≤ n+3 ∧ Admissible (n+3) h) = (fun _ : ℕ => True) := by
    funext n; apply propext; exact iff_true_intro ⟨by omega, admissible_model H fits (by omega)⟩
  rw [he]
  have lim := density_periodic (T:=1) (by decide) (p:=fun _ : ℕ => True) (fun _ => rfl)
  have hc : @Nat.count (fun _ : ℕ => True) (fun _ => Classical.propDecidable _) 1 = 1 := by
    letI : DecidablePred (fun _ : ℕ => True) := fun _ => Classical.propDecidable _
    rw [Subsingleton.elim (fun _ : ℕ => Classical.propDecidable True)
          (fun _ : ℕ => inferInstanceAs (Decidable True))]; decide
  simpa only [hc, Nat.cast_one, div_one] using lim

/-- At a nonmodel sign, the explicit omitted progression gives a strict upper-frequency gap. -/
theorem upper_density_gap {h : ℕ → ℤ} (bad : ¬ FitsModel h) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
      (@Nat.count (fun k => 3 ≤ k ∧ Admissible k h) (fun _ => Classical.propDecidable _) N : ℝ)/N
        < 1-1/(2*(d:ℝ)) := by
  unfold FitsModel at bad
  push Not at bad
  obtain ⟨n,odd,neq⟩ := bad
  have hn : n < 2^(max 3 n) := n.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  obtain ⟨j,hj,_,miss⟩ := forbidden_progression (le_max_left 3 n) hn odd neq
  let d := j-2
  have hd : 0 < d := by dsimp [d]; omega
  let R := fun k : ℕ => k%d ≠ 2%d
  have incl : ∀ k, (3 ≤ k ∧ Admissible k h) → R k := by
    rintro k ⟨hk,H⟩ eq
    exact miss k hk ((Nat.modEq_iff_dvd' (by omega : 2 ≤ k)).mp eq.symm) H
  have per : Function.Periodic R d := by intro k; simp [R]
  have cnt : @Nat.count R (fun _ => Classical.propDecidable _) d = d-1 := by
    letI : DecidablePred R := fun _ => Classical.propDecidable _
    rw [Nat.count_eq_card_filter_range]
    have eq : (range d).filter R = (range d).erase (2%d) := by
      ext k
      simp only [mem_filter, mem_range, mem_erase, R]
      constructor
      · rintro ⟨hk,h⟩; exact ⟨by simpa [Nat.mod_eq_of_lt hk] using h,hk⟩
      · rintro ⟨h,hk⟩; exact ⟨hk,by simpa [Nat.mod_eq_of_lt hk] using h⟩
    rw [eq,card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ hd)),card_range]
  have lim := density_periodic hd per
  rw [cnt] at lim
  have dr : (0:ℝ) < d := by exact_mod_cast hd
  have gap : ((d-1 : ℕ):ℝ)/d < 1-1/(2*(d:ℝ)) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    field_simp
    linarith
  refine ⟨d,hd,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds gap)] with N hN
  exact lt_of_le_of_lt (freq_le incl N) hN

/-- Unconditional classification at upper density one. -/
theorem upper_density_one_iff_model {h : ℕ → ℤ} (H : OddSign h) :
    UpperDensityOne (fun k => 3 ≤ k ∧ Admissible k h) ↔ FitsModel h := by
  constructor
  · intro dense
    by_contra bad
    obtain ⟨d,hd,gap⟩ := upper_density_gap bad
    have dr : (0:ℝ) < d := by exact_mod_cast hd
    exact ((dense (1/(2*(d:ℝ))) (by positivity)).and_eventually gap).exists.elim
      (fun _ hh => (lt_asymm hh.1 hh.2))
  · intro fits ε pos
    exact ((model_density H fits).eventually (lt_mem_nhds (by linarith : 1-ε < 1))).frequently

/-- Conditional positive-upper-density classification. For a bounded nonnegative
proportion, failure to converge to zero is equivalent to positive upper density. -/
theorem positive_upper_density_iff_model (rich : ∀ p, 11 ≤ p → p.Prime → RichSeeds p)
    {h : ℕ → ℤ} (H : OddSign h) :
    (¬ HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0) ↔ FitsModel h := by
  constructor
  · intro pos; by_contra bad; exact pos (fixed_sign_density_zero rich bad)
  · intro fits zero
    have eq := tendsto_nhds_unique (model_density H fits) zero
    norm_num at eq

end DyadicSign

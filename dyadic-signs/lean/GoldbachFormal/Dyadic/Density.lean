import GoldbachFormal.Dyadic.DensityCounting
import GoldbachFormal.Dyadic.Qualifying
import GoldbachFormal.Dyadic.Main

/-! # Density of the exponents covered by the dyadic forcing certificate

The exceptional integers are the disjoint sets of small multiples of
integers coprime to the primorial. Each set has an explicit period.
-/

namespace DyadicSign

open Filter Finset
open scoped Topology Classical BigOperators

private def scaledUnits (c P n : ℕ) : Prop :=
  ∃ m, n = c*m ∧ Nat.Coprime m P

private theorem scaled_period {c P : ℕ} (hc : 0 < c) :
    Function.Periodic (scaledUnits c P) (c*P) := by
  intro n
  apply propext
  constructor
  · rintro ⟨m, he, hcp⟩
    have hPm : P ≤ m := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left _ _) he.le) hc
    have hsub : m - P + P = m := Nat.sub_add_cancel hPm
    refine ⟨m-P, ?_, ?_⟩
    · have h := congrArg (fun t ↦ c*t) hsub
      rw [Nat.mul_add, ← he] at h
      omega
    · rw [← hsub] at hcp
      exact (Nat.periodic_coprime P (m-P)).to_iff.mp hcp.symm |>.symm
  · rintro ⟨m, rfl, hm⟩
    exact ⟨m+P, (Nat.mul_add ..).symm, ((Nat.periodic_coprime P m).to_iff.mpr hm.symm).symm⟩

private theorem scaled_count {c P : ℕ} (hc : 0 < c) :
    Nat.count (scaledUnits c P) (c*P) = P.totient := by
  rw [Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]
  symm
  apply Finset.card_bij (fun x _ ↦ c*x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hx.1 hc, x, rfl, hx.2.symm⟩
  · intro a ha b hb he
    exact Nat.eq_of_mul_eq_mul_left hc he
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hlt, m, rfl, hm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.mul_lt_mul_left hc).mp (Finset.mem_range.mp hlt)), hm.symm⟩, rfl⟩

private theorem density_scaled {c P : ℕ} (hc : 0 < c) (hP : 0 < P) :
    HasNaturalDensity (scaledUnits c P) ((P.totient : ℝ) / (c*P)) := by
  simpa only [scaled_count hc, Nat.cast_mul] using density_periodic (Nat.mul_pos hc hP) (scaled_period hc)

private theorem count_independent {p : ℕ → Prop} (a b : DecidablePred p) (n : ℕ) :
    @Nat.count p a n = @Nat.count p b n := by rw [Subsingleton.elim a b]

private theorem density_union {p q : ℕ → Prop} {a b : ℝ}
    (hp : HasNaturalDensity p a) (hq : HasNaturalDensity q b) (hd : ∀ n, p n → q n → False) :
    HasNaturalDensity (fun n ↦ p n ∨ q n) (a + b) := by
  have he (N) : Nat.count (fun n ↦ p n ∨ q n) N = Nat.count p N + Nat.count q N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ p, Nat.count_succ q, ih]
      by_cases h : p n
      · have hnq : ¬q n := hd n h
        simp [h, hnq, Nat.add_right_comm]
      · by_cases j : q n <;> simp [h, j, Nat.add_assoc]
  apply (hp.add hq).congr
  intro n
  rw [count_independent (fun n ↦ Classical.propDecidable (p n ∨ q n))
    (fun n ↦ inferInstanceAs (Decidable (p n ∨ q n))) n, he n, Nat.cast_add, add_div]

private theorem density_compl {p : ℕ → Prop} {a : ℝ} (hp : HasNaturalDensity p a) :
    HasNaturalDensity (fun n ↦ ¬ p n) (1-a) := by
  have he (N) : Nat.count p N + Nat.count (fun n ↦ ¬p n) N = N := by
    simp only [Nat.count_eq_card_filter_range, Finset.card_filter_add_card_filter_not,
      Finset.card_range]
  apply (tendsto_const_nhds.sub hp).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he' : (Nat.count p n : ℝ) + (Nat.count (fun n ↦ ¬p n) n : ℝ) = n := by exact_mod_cast he n
  change 1 - (Nat.count p n : ℝ) / n = _ / _
  rw [count_independent (fun n ↦ Classical.propDecidable (¬ p n))
    (fun n ↦ inferInstanceAs (Decidable (¬p n))) n]
  field_simp
  exact (sub_eq_iff_eq_add).mpr (by simpa only [add_comm] using he'.symm)

private theorem density_union_small {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 5) :
    HasNaturalDensity (fun n ↦ ∃ c ∈ s, scaledUnits c (primorial 2048) n)
      (∑ c ∈ s, ((primorial 2048).totient : ℝ) / (c * (primorial 2048 : ℕ))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold HasNaturalDensity
    have hempty (n : ℕ) : @Nat.count (fun _ ↦ False) (fun _ ↦ Classical.propDecidable False) n = 0 :=
      (count_independent _ (fun _ ↦ inferInstanceAs (Decidable False)) n).trans (Nat.count_false n)
    simpa only [hempty, Nat.cast_zero, zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  | @insert c s hcs ih =>
    have hc := hs (Finset.mem_insert_self c s)
    have hss := Finset.Subset.trans (Finset.subset_insert c s) hs
    rw [Finset.sum_insert hcs]
    simp only [Finset.exists_mem_insert]
    apply density_union (density_scaled (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hc).1)
      (primorial_pos _)) (ih hss)
    rintro n ⟨m, hm, hmp⟩ ⟨d, hd, r, hr, hrp⟩
    exact hcs ((small_factor_unique hc (hss hd) hmp hrp (hm.symm.trans hr)) ▸ hd)


private theorem five_densities (P : ℕ) :
    (∑ c ∈ Finset.Icc 1 5, (P.totient : ℝ) / ((c : ℕ) * (P : ℝ))) =
      137/60 * ((P.totient : ℝ) / P) := by
  have h : Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  rw [h]
  norm_num [Finset.sum_insert, div_mul_eq_div_div_swap]
  ring

private theorem totient_proportion (m : ℕ) :
    ((primorial m).totient : ℝ) / primorial m =
      ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) := by
  have h := Nat.totient_eq_mul_prod_factors (primorial m)
  rw [primeFactors_primorial] at h
  have h' : ((primorial m).totient : ℝ) =
      (primorial m : ℕ) * ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) := by
    have hh := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using hh
  have hn : (primorial m : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero m
  apply (div_eq_iff hn).2
  rw [h', mul_comm]

/-- The exponents satisfying the divisor hypothesis in Theorem 1.6. -/
def QualifyingExponent (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ d : ℕ, 6 ≤ d ∧ d ≤ 2048 ∧ d ∣ k - 2

/-- Exact natural density of the exponents to which the forcing certificate applies. -/
theorem qualifying_density : HasNaturalDensity QualifyingExponent
    (1 - (137/60) * ∏ p ∈ Nat.primesLE 2048, (1 - (p : ℝ)⁻¹)) := by
  let bad := fun n ↦ ∃ c ∈ Finset.Icc 1 5, scaledUnits c (primorial 2048) n
  have h := density_union_small (s := Finset.Icc 1 5) (Finset.Subset.refl _)
  rw [five_densities _, totient_proportion] at h
  have good := density_compl h
  apply (density_translate (p := QualifyingExponent) 3).mp
  have hshift := (density_translate (p := fun n ↦ ¬bad n) 1).mpr good
  have he : (fun n ↦ ¬bad (n+1)) = (fun n ↦ QualifyingExponent (n+3)) := by
    funext n
    apply propext
    change (¬ ∃ c ∈ Finset.Icc 1 5, ∃ m, n+1 = c*m ∧ Nat.Coprime m (primorial 2048)) ↔ _
    rw [← noDivisor_iff (by omega : 0 < n+1)]
    simp [QualifyingExponent, show n+3-2 = n+1 by omega]
  exact he ▸ hshift

/-- Both clauses of the paper's computer-assisted Theorem 1.6. -/
theorem forcing_and_density :
    (∀ {k : ℕ}, QualifyingExponent k → ∀ {h : ℕ → ℤ}, Admissible k h →
      ∀ {p : ℕ}, p.Prime → 3 ≤ p → p ≤ 83 → h p = h 3 ^ bexp p) ∧
    HasNaturalDensity QualifyingExponent
      (1 - (137/60) * ∏ p ∈ Nat.primesLE 2048, (1 - (p : ℝ)⁻¹)) := by
  refine ⟨?_, qualifying_density⟩
  rintro k ⟨hk, d, hd6, hd, hdk⟩ h H p hp hp3 hp83
  exact forced_of_dvd hk hd6 hd hdk H hp hp3 hp83

end DyadicSign

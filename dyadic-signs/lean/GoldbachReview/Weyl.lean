import GoldbachFormal.Dyadic.PrimeClassification

/-!
# Weyl's criterion along the primes 1 modulo 4 (review module, 2026-11-25)

From `PrimeRotation.primeCancellation` and `PrimeCounts.one_mod_four_share` we
prove `PellConstruction.PrimeIntervalDistribution`: for irrational `θ`, real `β`
and `0 ≤ a < b ≤ 1`, the number of primes `ℓ < N`, `ℓ ≡ 1 (mod 4)`, with
`a ≤ {θ ℓ + β} < b`, divided by the number of all primes below `N`, tends to
`(b - a) / 2`.

The proof compares the prime averages with the Riemann averages over the points
`j / M`. Both agree on every character of the circle once `M` exceeds its
frequency, hence on trigonometric polynomials, hence approximately on continuous
functions (Stone–Weierstrass). Interval indicators are then squeezed between
trapezoids. No integral is used. The statement is qualitative: no rate.
-/

open Finset Filter
open scoped Topology

namespace DyadicSign.Review
open PrimeRotation PellConstruction

/-- The primes below `N` in the class 1 modulo 4. -/
def classPrimes (N : ℕ) : Finset ℕ := N.primesBelow.filter (fun p => p % 4 = 1)

theorem classPrimes_card (N : ℕ) :
    (classPrimes N).card = Nat.count (fun p : ℕ => p.Prime ∧ p % 4 = 1) N := by
  simp [classPrimes, Nat.primesBelow_eq_filter_range, Nat.count_eq_card_filter_range,
    Finset.filter_filter]

theorem classPrimes_card_le (N : ℕ) : (classPrimes N).card ≤ N.primesBelow.card :=
  card_le_card (filter_subset _ _)

/-- Average over the class primes below `N` of a function on the circle, evaluated
at the rotation points, normalised by the number of all primes below `N`. -/
noncomputable def avg (θ β : ℝ) (N : ℕ) (f : UnitAddCircle → ℂ) : ℂ :=
  (∑ ℓ ∈ classPrimes N, f ((θ * ℓ + β : ℝ) : UnitAddCircle)) / N.primesBelow.card

/-- Riemann average over the points `j / M`. -/
noncomputable def ref (M : ℕ) (f : UnitAddCircle → ℂ) : ℂ :=
  (∑ j ∈ range M, f (((j : ℝ) / M : ℝ) : UnitAddCircle)) / M

theorem fourier_coe_eq_phase (n : ℤ) (x : ℝ) :
    fourier n ((x : ℝ) : UnitAddCircle) = phase (n * x) := by
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  ring

theorem avg_fourier_tendsto_zero {θ : ℝ} (hθ : Irrational θ) (β : ℝ) {n : ℤ} (hn : n ≠ 0) :
    Tendsto (fun N => avg θ β N (fourier n)) atTop (𝓝 0) := by
  have hirr : Irrational ((n : ℝ) * θ) := hθ.intCast_mul hn
  have lim := (one_mod_four_cancellation primeCancellation hirr).const_mul (phase (n * β))
  rw [mul_zero] at lim
  refine lim.congr fun N => ?_
  unfold avg primeMean classPrimes
  rw [sum_filter, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · rw [fourier_coe_eq_phase, ← phase_add]
    congr 1
    ring
  · simp

theorem avg_fourier_zero_tendsto (θ β : ℝ) :
    Tendsto (fun N => avg θ β N (fourier 0)) atTop (𝓝 (1 / 2 : ℂ)) := by
  have lim := (Complex.continuous_ofReal.tendsto _).comp PrimeCounts.one_mod_four_share
  simpa [avg, fourier_zero, classPrimes_card, Nat.primesBelow_card_eq_primeCounting',
    Nat.primeCounting', Function.comp_def] using lim

theorem ref_fourier {M : ℕ} (hM : 0 < M) (n : ℤ) :
    ref M (fourier n) = if (M : ℤ) ∣ n then 1 else 0 := by
  have h := sum_phase_rat ((M : ℚ)⁻¹) n
  rw [Rat.inv_natCast_den_of_pos hM] at h
  have e : ∑ j ∈ range M, fourier n (((j : ℝ) / M : ℝ) : UnitAddCircle) =
      ∑ u ∈ range M, phase ((((M : ℚ)⁻¹ : ℚ) : ℝ) * u * n) := by
    refine sum_congr rfl fun j _ => ?_
    rw [fourier_coe_eq_phase]
    congr 1
    push_cast
    ring
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold ref
  rw [e, h]
  split_ifs
  · exact div_self hM0
  · simp


/-! ### Linearity and trigonometric polynomials -/

theorem avg_add (θ β : ℝ) (N : ℕ) (f g : C(UnitAddCircle, ℂ)) :
    avg θ β N (⇑(f + g)) = avg θ β N f + avg θ β N g := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_smul (θ β : ℝ) (N : ℕ) (c : ℂ) (f : C(UnitAddCircle, ℂ)) :
    avg θ β N (⇑(c • f)) = c * avg θ β N f := by
  unfold avg
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sum, mul_div_assoc]

theorem ref_add (M : ℕ) (f g : C(UnitAddCircle, ℂ)) :
    ref M (⇑(f + g)) = ref M f + ref M g := by
  simp [ref, sum_add_distrib, add_div]

theorem ref_smul (M : ℕ) (c : ℂ) (f : C(UnitAddCircle, ℂ)) :
    ref M (⇑(c • f)) = c * ref M f := by
  unfold ref
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sum, mul_div_assoc]

/-- The prime averages and half the Riemann averages of `g` have the same limit
behaviour for every sufficiently fine grid. -/
def Agrees (θ β : ℝ) (g : UnitAddCircle → ℂ) : Prop :=
  ∃ M₀ : ℕ, ∀ M ≥ M₀, Tendsto (fun N => avg θ β N g - 1 / 2 * ref M g) atTop (𝓝 0)

theorem agrees_span {θ : ℝ} (hθ : Irrational θ) (β : ℝ) {g : C(UnitAddCircle, ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) : Agrees θ β g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, fun M hM => ?_⟩
      have h1 : ref M (fourier 0) = 1 := by rw [ref_fourier (by omega)]; simp
      have lim := (avg_fourier_zero_tendsto θ β).sub_const (1 / 2 : ℂ)
      simpa [h1] using lim
    · refine ⟨n.natAbs + 1, fun M hM => ?_⟩
      have h0 : ref M (fourier n) = 0 := by
        rw [ref_fourier (by omega), if_neg]
        intro hd
        refine hn (Int.eq_zero_of_abs_lt_dvd hd ?_)
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (by omega : n.natAbs < M)
      simpa [h0] using avg_fourier_tendsto_zero hθ β hn
  | zero => exact ⟨0, fun M _ => by simp [avg, ref]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Mx, hx⟩ := ihx
    obtain ⟨My, hy⟩ := ihy
    refine ⟨max Mx My, fun M hM => ?_⟩
    have lim := (hx M (le_trans (le_max_left _ _) hM)).add (hy M (le_trans (le_max_right _ _) hM))
    rw [add_zero] at lim
    refine lim.congr fun N => ?_
    rw [avg_add, ref_add]
    ring
  | smul c x _ ih =>
    obtain ⟨M₀, h⟩ := ih
    refine ⟨M₀, fun M hM => ?_⟩
    have lim := (h M hM).const_mul c
    rw [mul_zero] at lim
    refine lim.congr fun N => ?_
    rw [avg_smul, ref_smul]
    ring

/-! ### Continuous functions -/

theorem norm_avg_sub_le (θ β : ℝ) (N : ℕ) (f g : UnitAddCircle → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, ‖f x - g x‖ ≤ ε) : ‖avg θ β N f - avg θ β N g‖ ≤ ε := by
  unfold avg
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N.primesBelow.card with h0 | hpos
  · simp [h0, hε]
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    calc ‖∑ ℓ ∈ classPrimes N, (f ((θ * ℓ + β : ℝ) : UnitAddCircle) -
            g ((θ * ℓ + β : ℝ) : UnitAddCircle))‖
        ≤ ∑ _ℓ ∈ classPrimes N, ε := norm_sum_le_of_le _ (fun ℓ _ => h _)
      _ = (classPrimes N).card * ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ε * N.primesBelow.card := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast classPrimes_card_le N) hε

theorem norm_ref_sub_le (M : ℕ) (f g : UnitAddCircle → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, ‖f x - g x‖ ≤ ε) : ‖ref M f - ref M g‖ ≤ ε := by
  unfold ref
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · simp [h0, hε]
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    calc ‖∑ j ∈ range M, (f (((j : ℝ) / M : ℝ) : UnitAddCircle) -
            g (((j : ℝ) / M : ℝ) : UnitAddCircle))‖
        ≤ ∑ _j ∈ range M, ε := norm_sum_le_of_le _ (fun j _ => h _)
      _ = ε * M := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Prime averages of a continuous function are within `ε` of half its Riemann
averages, for every fine enough grid and then every large enough cutoff. -/
theorem approx_continuous {θ : ℝ} (hθ : Irrational θ) (β : ℝ) (f : C(UnitAddCircle, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ᶠ N in atTop, ‖avg θ β N f - 1 / 2 * ref M f‖ ≤ ε := by
  have hf : f ∈ closure ((Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
      Submodule ℂ C(UnitAddCircle, ℂ)) : Set C(UnitAddCircle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  have hpt : ∀ x, ‖f x - g x‖ ≤ ε / 3 := fun x => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans hd.le
  obtain ⟨M₀, hM⟩ := agrees_span hθ β hg
  refine ⟨M₀, fun M hMge => ?_⟩
  have ev := (hM M hMge).eventually (Metric.closedBall_mem_nhds 0 (by positivity : 0 < ε / 3))
  filter_upwards [ev] with N hN
  rw [dist_zero_right] at hN
  have h1 := norm_avg_sub_le θ β N f g (by positivity) hpt
  have h2 := norm_ref_sub_le M f g (by positivity) hpt
  have h3 : ‖(1 / 2 : ℂ) * (ref M f - ref M g)‖ ≤ 1 / 2 * (ε / 3) := by
    rw [norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have split : avg θ β N f - 1 / 2 * ref M f =
      (avg θ β N f - avg θ β N g) + (avg θ β N g - 1 / 2 * ref M g) -
        1 / 2 * (ref M f - ref M g) := by ring
  rw [split]
  calc ‖(avg θ β N f - avg θ β N g) + (avg θ β N g - 1 / 2 * ref M g) -
          1 / 2 * (ref M f - ref M g)‖
      ≤ ‖(avg θ β N f - avg θ β N g) + (avg θ β N g - 1 / 2 * ref M g)‖ +
          ‖(1 / 2 : ℂ) * (ref M f - ref M g)‖ := norm_sub_le _ _
    _ ≤ (‖avg θ β N f - avg θ β N g‖ + ‖avg θ β N g - 1 / 2 * ref M g‖) +
          ‖(1 / 2 : ℂ) * (ref M f - ref M g)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (ε / 3 + ε / 3) + 1 / 2 * (ε / 3) := by gcongr
    _ ≤ ε := by linarith


/-! ### Real functions through the fractional part -/

/-- A real function, continuous on `[0, 1]` with equal endpoint values, as a
complex continuous function on the circle. -/
noncomputable def circleMap (g : ℝ → ℝ) (h01 : g 0 = g 1)
    (hc : ContinuousOn g (Set.Icc 0 1)) : C(UnitAddCircle, ℂ) :=
  ⟨fun x => ((AddCircle.liftIco 1 0 g x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (AddCircle.liftIco_zero_continuous h01 hc)⟩

theorem circleMap_coe (g : ℝ → ℝ) (h01 : g 0 = g 1) (hc : ContinuousOn g (Set.Icc 0 1))
    (x : ℝ) : circleMap g h01 hc (x : UnitAddCircle) = ((g (Int.fract x) : ℝ) : ℂ) := by
  have hx : ((x : ℝ) : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) :=
    (AddCircle.coe_fract x).symm
  change ((AddCircle.liftIco 1 0 g (x : UnitAddCircle) : ℝ) : ℂ) = _
  rw [hx, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]

/-- Real prime average of `g` at the fractional parts of the rotation points. -/
noncomputable def avgR (θ β : ℝ) (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∑ ℓ ∈ classPrimes N, g (Int.fract (θ * ℓ + β))) / N.primesBelow.card

/-- Real Riemann average of `g` over the points `j / M`. -/
noncomputable def refR (M : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∑ j ∈ range M, g ((j : ℝ) / M)) / M

theorem avg_circleMap (θ β : ℝ) (N : ℕ) (g : ℝ → ℝ) (h01 : g 0 = g 1)
    (hc : ContinuousOn g (Set.Icc 0 1)) :
    avg θ β N (circleMap g h01 hc) = ((avgR θ β N g : ℝ) : ℂ) := by
  unfold avg avgR
  rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 1
  exact sum_congr rfl fun ℓ _ => circleMap_coe g h01 hc _

theorem ref_circleMap (M : ℕ) (g : ℝ → ℝ) (h01 : g 0 = g 1)
    (hc : ContinuousOn g (Set.Icc 0 1)) :
    ref M (circleMap g h01 hc) = ((refR M g : ℝ) : ℂ) := by
  unfold ref refR
  rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjM : j < M := mem_range.mp hj
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hfr : Int.fract ((j : ℝ) / M) = (j : ℝ) / M :=
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hM).mpr (by exact_mod_cast hjM)⟩
  rw [circleMap_coe, hfr]

theorem approx_real {θ : ℝ} (hθ : Irrational θ) (β : ℝ) {g : ℝ → ℝ} (h01 : g 0 = g 1)
    (hc : ContinuousOn g (Set.Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ᶠ N in atTop, |avgR θ β N g - 1 / 2 * refR M g| ≤ ε := by
  obtain ⟨M₀, h⟩ := approx_continuous hθ β (circleMap g h01 hc) hε
  refine ⟨M₀, fun M hM => (h M hM).mono fun N hN => ?_⟩
  rw [avg_circleMap, ref_circleMap] at hN
  have e : ((avgR θ β N g : ℝ) : ℂ) - 1 / 2 * ((refR M g : ℝ) : ℂ) =
      ((avgR θ β N g - 1 / 2 * refR M g : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [e, Complex.norm_real, Real.norm_eq_abs] at hN

/-! ### Trapezoids -/

/-- The trapezoid that is `0` outside `(lo, hi)` and `1` on `[lo + η, hi - η]`. -/
noncomputable def trap (lo hi η t : ℝ) : ℝ := max 0 (min 1 (min ((t - lo) / η) ((hi - t) / η)))

theorem trap_continuous (lo hi η : ℝ) : Continuous (trap lo hi η) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_id).div_const _)))

theorem trap_nonneg (lo hi η t : ℝ) : 0 ≤ trap lo hi η t := le_max_left _ _

theorem trap_le_one (lo hi η t : ℝ) : trap lo hi η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem trap_eq_zero_of_le {lo hi η t : ℝ} (hη : 0 < η) (h : t ≤ lo) : trap lo hi η t = 0 := by
  unfold trap
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le))

theorem trap_eq_zero_of_ge {lo hi η t : ℝ} (hη : 0 < η) (h : hi ≤ t) : trap lo hi η t = 0 := by
  unfold trap
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le))

theorem trap_eq_one {lo hi η t : ℝ} (hη : 0 < η) (h1 : lo + η ≤ t) (h2 : t ≤ hi - η) :
    trap lo hi η t = 1 := by
  unfold trap
  have a1 : 1 ≤ (t - lo) / η := by rw [le_div_iff₀ hη]; linarith
  have a2 : 1 ≤ (hi - t) / η := by rw [le_div_iff₀ hη]; linarith
  rw [min_eq_left (le_min a1 a2)]
  exact max_eq_right zero_le_one

/-- Away from `(lo, hi)` the trapezoid vanishes; so it is at most the indicator of
that open interval. -/
theorem trap_le_indicator {lo hi η : ℝ} (hη : 0 < η) (t : ℝ) :
    trap lo hi η t ≤ if lo < t ∧ t < hi then 1 else 0 := by
  split_ifs with h
  · exact trap_le_one _ _ _ _
  · rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · exact (trap_eq_zero_of_le hη h).le
    · exact (trap_eq_zero_of_ge hη h).le

/-! ### Counting grid points in an interval -/

theorem card_grid_Ioo_le {M : ℕ} (hM : 0 < M) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    ((((range M).filter (fun j : ℕ => c < (j : ℝ) / M ∧ (j : ℝ) / M < d)).card : ℕ) : ℝ) ≤ (d - c) * M + 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcM : 0 ≤ c * M := by positivity
  have hdM : 0 ≤ d * M := by nlinarith
  have sub : (range M).filter (fun j : ℕ => c < (j : ℝ) / M ∧ (j : ℝ) / M < d) ⊆ Ioo ⌊c * M⌋₊ ⌈d * M⌉₊ := by
    intro j hj
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hj
    rw [lt_div_iff₀ hMr] at h1
    rw [div_lt_iff₀ hMr] at h2
    exact mem_Ioo.mpr ⟨(Nat.floor_lt hcM).mpr h1, Nat.lt_ceil.mpr h2⟩
  have hcard := card_le_card sub
  rw [Nat.card_Ioo] at hcard
  have h1 : ((⌈d * M⌉₊ : ℕ) : ℝ) < d * M + 1 := Nat.ceil_lt_add_one hdM
  have h2 : c * M < (⌊c * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases le_or_gt (⌊c * M⌋₊ + 1) ⌈d * M⌉₊ with hle | hgt
  · have hcast : ((⌈d * M⌉₊ - ⌊c * M⌋₊ - 1 : ℕ) : ℝ) = (⌈d * M⌉₊ : ℝ) - ⌊c * M⌋₊ - 1 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    have hc' : ((((range M).filter (fun j : ℕ => c < (j : ℝ) / M ∧ (j : ℝ) / M < d)).card : ℕ) : ℝ) ≤
        ((⌈d * M⌉₊ - ⌊c * M⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [hcast] at hc'
    linarith
  · have h0 : ⌈d * M⌉₊ - ⌊c * M⌋₊ - 1 = 0 := by omega
    rw [h0] at hcard
    have hz : ((((range M).filter (fun j : ℕ => c < (j : ℝ) / M ∧ (j : ℝ) / M < d)).card : ℕ) : ℝ) = 0 := by
      exact_mod_cast Nat.le_zero.mp hcard
    rw [hz]
    nlinarith

theorem card_grid_Icc_ge {M : ℕ} (hM : 0 < M) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hd : d < 1) :
    (d - c) * M - 1 ≤ ((((range M).filter (fun j : ℕ => c ≤ (j : ℝ) / M ∧ (j : ℝ) / M ≤ d)).card : ℕ) : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hdM : 0 ≤ d * M := by nlinarith
  have sub : Icc ⌈c * M⌉₊ ⌊d * M⌋₊ ⊆ (range M).filter (fun j : ℕ => c ≤ (j : ℝ) / M ∧ (j : ℝ) / M ≤ d) := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    have g1 : c * M ≤ j := Nat.ceil_le.mp h1
    have g2 : (j : ℝ) ≤ d * M := (Nat.le_floor_iff hdM).mp h2
    have hjM : (j : ℝ) < M := by nlinarith
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hjM),
      (le_div_iff₀ hMr).mpr g1, (div_le_iff₀ hMr).mpr g2⟩
  have hcard := card_le_card sub
  rw [Nat.card_Icc] at hcard
  have h1 : d * M < (⌊d * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌈c * M⌉₊ : ℕ) : ℝ) < c * M + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : ⌊d * M⌋₊ + 1 ≤ (⌊d * M⌋₊ + 1 - ⌈c * M⌉₊) + ⌈c * M⌉₊ := le_tsub_add
  have h4 : ((⌊d * M⌋₊ : ℕ) : ℝ) + 1 ≤
      ((((range M).filter (fun j : ℕ => c ≤ (j : ℝ) / M ∧ (j : ℝ) / M ≤ d)).card : ℕ) : ℝ) + ⌈c * M⌉₊ := by
    have : ⌊d * M⌋₊ + 1 ≤ ((range M).filter (fun j : ℕ => c ≤ (j : ℝ) / M ∧ (j : ℝ) / M ≤ d)).card + ⌈c * M⌉₊ :=
      h3.trans (Nat.add_le_add_right hcard _)
    exact_mod_cast this
  linarith


/-! ### Intervals strictly inside `(0, 1)` -/

/-- The number of class primes below `N` whose rotation point has fractional part
in `[a, b)`. -/
noncomputable def arcCount (θ β a b : ℝ) (N : ℕ) : ℕ :=
  ((classPrimes N).filter
    (fun ℓ : ℕ => a ≤ Int.fract (θ * ℓ + β) ∧ Int.fract (θ * ℓ + β) < b)).card

theorem arcCount_upper {θ : ℝ} (hθ : Irrational θ) (β : ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (arcCount θ β a b N : ℝ) / N.primesBelow.card ≤ (b - a) / 2 + ε := by
  obtain ⟨η, hη, hηa, hηb, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ a ∧ η ≤ 1 - b ∧ η ≤ ε / 3 :=
    ⟨min (min a (1 - b)) (ε / 3), lt_min (lt_min ha (by linarith)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have h01 : trap (a - η) (b + η) η 0 = trap (a - η) (b + η) η 1 := by
    rw [trap_eq_zero_of_le hη (by linarith), trap_eq_zero_of_ge hη (by linarith)]
  have hc : ContinuousOn (trap (a - η) (b + η) η) (Set.Icc 0 1) :=
    (trap_continuous _ _ _).continuousOn
  obtain ⟨M₀, hM₀⟩ := approx_real hθ β h01 hc (by positivity : 0 < ε / 3)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (3 / ε)
  obtain ⟨M, hMge, hM1, hMpos⟩ : ∃ M : ℕ, M ≥ M₀ ∧ M₁ ≤ M ∧ 0 < M :=
    ⟨max (max M₀ M₁) 1, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMinv : 1 / (M : ℝ) ≤ ε / 3 := by
    have h3 : 3 / ε < M := lt_of_lt_of_le hM₁ (by exact_mod_cast hM1)
    rw [div_le_iff₀ hMr]
    have := (div_lt_iff₀ hε).mp h3
    linarith
  have href : refR M (trap (a - η) (b + η) η) ≤ (b - a + 2 * η) + 1 / M := by
    unfold refR
    rw [div_le_iff₀ hMr]
    calc ∑ j ∈ range M, trap (a - η) (b + η) η ((j : ℝ) / M)
        ≤ ∑ j ∈ range M, (if a - η < (j : ℝ) / M ∧ (j : ℝ) / M < b + η then (1 : ℝ) else 0) :=
          sum_le_sum fun j _ => trap_le_indicator hη _
      _ = (((range M).filter
            (fun j : ℕ => a - η < (j : ℝ) / M ∧ (j : ℝ) / M < b + η)).card : ℝ) := by
          rw [sum_boole]
      _ ≤ ((b + η) - (a - η)) * M + 1 := card_grid_Ioo_le hMpos (by linarith) (by linarith)
      _ = ((b - a + 2 * η) + 1 / M) * M := by
          field_simp
          ring
  filter_upwards [hM₀ M hMge] with N hN
  have hup : avgR θ β N (trap (a - η) (b + η) η) ≤
      1 / 2 * refR M (trap (a - η) (b + η) η) + ε / 3 := by
    linarith [(abs_le.mp hN).2]
  have hcount : (arcCount θ β a b N : ℝ) / N.primesBelow.card ≤
      avgR θ β N (trap (a - η) (b + η) η) := by
    unfold arcCount avgR
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [card_filter]
    push_cast
    apply sum_le_sum
    intro ℓ _
    split_ifs with h
    · exact (trap_eq_one hη (by linarith [h.1]) (by linarith [h.2])).ge
    · exact trap_nonneg _ _ _ _
  linarith

theorem arcCount_lower {θ : ℝ} (hθ : Irrational θ) (β : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (b - a) / 2 - ε ≤ (arcCount θ β a b N : ℝ) / N.primesBelow.card := by
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (b - a) / 4 ∧ η ≤ ε / 3 :=
    ⟨min ((b - a) / 4) (ε / 3), lt_min (by linarith) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have h01 : trap a b η 0 = trap a b η 1 := by
    rw [trap_eq_zero_of_le hη ha, trap_eq_zero_of_ge hη hb]
  have hc : ContinuousOn (trap a b η) (Set.Icc 0 1) := (trap_continuous _ _ _).continuousOn
  obtain ⟨M₀, hM₀⟩ := approx_real hθ β h01 hc (by positivity : 0 < ε / 3)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (3 / ε)
  obtain ⟨M, hMge, hM1, hMpos⟩ : ∃ M : ℕ, M ≥ M₀ ∧ M₁ ≤ M ∧ 0 < M :=
    ⟨max (max M₀ M₁) 1, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMinv : 1 / (M : ℝ) ≤ ε / 3 := by
    have h3 : 3 / ε < M := lt_of_lt_of_le hM₁ (by exact_mod_cast hM1)
    rw [div_le_iff₀ hMr]
    have := (div_lt_iff₀ hε).mp h3
    linarith
  have href : (b - a - 2 * η) - 1 / M ≤ refR M (trap a b η) := by
    unfold refR
    rw [le_div_iff₀ hMr]
    calc ((b - a - 2 * η) - 1 / M) * M = ((b - η) - (a + η)) * M - 1 := by
          field_simp
          ring
      _ ≤ (((range M).filter
            (fun j : ℕ => a + η ≤ (j : ℝ) / M ∧ (j : ℝ) / M ≤ b - η)).card : ℝ) :=
          card_grid_Icc_ge hMpos (by linarith) (by linarith) (by linarith)
      _ = ∑ j ∈ range M, (if a + η ≤ (j : ℝ) / M ∧ (j : ℝ) / M ≤ b - η then (1 : ℝ) else 0) := by
          rw [sum_boole]
      _ ≤ ∑ j ∈ range M, trap a b η ((j : ℝ) / M) := sum_le_sum fun j _ => by
          split_ifs with h
          · exact (trap_eq_one hη h.1 h.2).ge
          · exact trap_nonneg _ _ _ _
  filter_upwards [hM₀ M hMge] with N hN
  have hlow : 1 / 2 * refR M (trap a b η) - ε / 3 ≤ avgR θ β N (trap a b η) := by
    linarith [(abs_le.mp hN).1]
  have hcount : avgR θ β N (trap a b η) ≤ (arcCount θ β a b N : ℝ) / N.primesBelow.card := by
    unfold arcCount avgR
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [card_filter]
    push_cast
    apply sum_le_sum
    intro ℓ _
    refine (trap_le_indicator hη (Int.fract (θ * ℓ + β))).trans ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1.le, h1.2⟩ h2
    · exact zero_le_one
    · exact le_rfl
  linarith

theorem arcCount_tendsto {θ : ℝ} (hθ : Irrational θ) (β : ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) :
    Tendsto (fun N => (arcCount θ β a b N : ℝ) / N.primesBelow.card) atTop
      (𝓝 ((b - a) / 2)) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    filter_upwards [arcCount_lower hθ β ha.le hab hb.le
      (ε := ((b - a) / 2 - l) / 2) (by linarith)] with N hN
    linarith
  · intro u hu
    filter_upwards [arcCount_upper hθ β ha hab hb
      (ε := (u - (b - a) / 2) / 2) (by linarith)] with N hN
    linarith

/-! ### Arbitrary intervals in `[0, 1]` -/

/-- Membership of the fractional part in `[a, b)` is unchanged by a shift that
keeps the interval inside `[0, 1]`. -/
theorem fract_shift_iff {x c a b : ℝ} (hac : 0 ≤ a + c) (hbc : b + c ≤ 1) (ha : 0 ≤ a)
    (hb : b ≤ 1) :
    (a ≤ Int.fract x ∧ Int.fract x < b) ↔
      (a + c ≤ Int.fract (x + c) ∧ Int.fract (x + c) < b + c) := by
  constructor
  · rintro ⟨h1, h2⟩
    have e : Int.fract (x + c) = Int.fract x + c := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
      rw [← Int.self_sub_fract x]
      ring
    rw [e]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have e : Int.fract x = Int.fract (x + c) - c := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x + c⌋, ?_⟩
      rw [← Int.self_sub_fract (x + c)]
      ring
    rw [e]
    exact ⟨by linarith, by linarith⟩

/-- **Prime interval equidistribution in the class 1 modulo 4.** This is the
statement `PellConstruction.PrimeIntervalDistribution`, the manuscript's
Lemma 5.2 for the residue class `1 (mod 4)`, proved from
`PrimeRotation.primeCancellation`. Qualitative: no rate. -/
theorem primeIntervalDistribution : PrimeIntervalDistribution := by
  intro θ β a b hθ ha hab hb
  have hprime : ∀ N : ℕ, ((N.primesBelow.card : ℕ) : ℝ) = (Nat.count Nat.Prime N : ℝ) := by
    intro N
    rw [Nat.primesBelow_card_eq_primeCounting']
    rfl
  rcases lt_or_ge (b - a) 1 with hlt | hge
  · -- shift the interval strictly inside `(0, 1)`
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - a - b) / 2 := ⟨_, rfl⟩
    have lim := arcCount_tendsto hθ (β + c) (a := a + c) (b := b + c)
      (by linarith) (by linarith) (by linarith)
    rw [show (b + c - (a + c)) / 2 = (b - a) / 2 by ring] at lim
    refine Tendsto.congr (fun N => ?_) lim
    rw [hprime N]
    congr 2
    rw [Nat.count_eq_card_filter_range, arcCount]
    congr 1
    ext ℓ
    simp only [mem_filter, mem_range, classPrimes, Nat.mem_primesBelow]
    have hs := fract_shift_iff (x := θ * ℓ + β) (c := c) (a := a) (b := b)
      (by linarith) (by linarith) ha hb
    rw [show θ * (ℓ : ℝ) + (β + c) = θ * ℓ + β + c by ring]
    tauto
  · -- the full circle
    have ha0 : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    subst ha0 hb1
    have lim := PrimeCounts.one_mod_four_share
    rw [show (1 / 2 : ℝ) = (1 - 0) / 2 by norm_num] at lim
    refine Tendsto.congr (fun N => ?_) lim
    congr 2
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext ℓ
    simp only [mem_filter, mem_range, Int.fract_nonneg, Int.fract_lt_one, and_true]

end DyadicSign.Review

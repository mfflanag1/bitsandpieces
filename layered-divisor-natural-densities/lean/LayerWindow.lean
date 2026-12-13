import PrimeCylinders

open Filter
open scoped BigOperators Topology
namespace DivisorLayer

structure Window where
  keys : Finset ℕ
  small : ℕ → Finset ℕ
  gap : ℕ → Finset ℕ
  bound : ℕ → ℕ
  small_prime : ∀ j ∈ keys, ∀ p ∈ small j, p.Prime
  gap_prime : ∀ j ∈ keys, ∀ p ∈ gap j, p.Prime

def Window.m (W : Window) (j n : ℕ) : ℕ := primePart (W.small j) n

def Window.q (W : Window) (j n : ℕ) : ℕ := otherPart (W.small j) n

def Window.cylinder (W : Window) (k j n : ℕ) : Prop :=
  PrimeGap (W.gap j) n ∧ ∃ a ∈ Finset.range (W.bound j+1),
    Layered a k ∧ PrimeFiber (W.small j) a n

def Window.approx (W : Window) (k n : ℕ) : Prop :=
  ∃ j ∈ W.keys, W.cylinder k j n

def Window.cylinderPeriod (W : Window) (j : ℕ) : ℕ :=
  gapPeriod (W.gap j) * ∏ a ∈ Finset.range (W.bound j+1), fiberPeriod (W.small j) a

def Window.period (W : Window) : ℕ := ∏ j ∈ W.keys, W.cylinderPeriod j

def Window.largestBound (W : Window) : ℕ := W.keys.sup W.bound

def Window.noGap (W : Window) (n : ℕ) : Prop :=
  ¬∃ j ∈ W.keys, PrimeGap (W.gap j) n

def Window.bigPart (W : Window) (j n : ℕ) : Prop :=
  PrimeGap (W.gap j) n ∧ W.bound j < W.m j n

def Window.thickTail (W : Window) (j n : ℕ) : Prop :=
  PrimeGap (W.gap j) n ∧ W.m j n ≤ W.bound j ∧
    ¬ sigma (W.m j n) * (sigma (W.q j n)-W.q j n) < W.q j n

def Window.exception (W : Window) (n : ℕ) : Prop :=
  n ≤ W.largestBound ∨ W.noGap n ∨
    ∃ j ∈ W.keys, W.bigPart j n ∨ W.thickTail j n

theorem Window.cylinderPeriod_pos (W : Window) {j : ℕ} (hj : j ∈ W.keys) : 0 < W.cylinderPeriod j :=
  Nat.mul_pos (gapPeriod_pos _ (W.gap_prime j hj))
    (Finset.prod_pos fun a _ => fiberPeriod_pos _ a (W.small_prime j hj))

theorem Window.period_pos (W : Window) : 0 < W.period :=
  Finset.prod_pos fun _ hj => W.cylinderPeriod_pos hj

theorem Window.cylinder_periodic (W : Window) (k j : ℕ) : RPeriodic (W.cylinderPeriod j) (W.cylinder k j) := by
  let L := W.cylinderPeriod j
  have hGap : RPeriodic L (PrimeGap (W.gap j)) :=
    (primeGap_periodic _).of_dvd (dvd_mul_right _ _)
  have hF : ∀ a ∈ Finset.range (W.bound j+1), RPeriodic L (PrimeFiber (W.small j) a) := by
    intro a ha
    have hm : fiberPeriod (W.small j) a ∣
        ∏ b ∈ Finset.range (W.bound j+1), fiberPeriod (W.small j) b :=
      Finset.dvd_prod_of_mem _ ha
    exact (primeFiber_periodic _ _).of_dvd (hm.trans (dvd_mul_left _ _))
  intro n
  constructor
  · rintro ⟨hg,a,ha,hl,hf⟩
    exact ⟨(hGap n).mp hg,a,ha,hl,(hF a ha n).mp hf⟩
  · rintro ⟨hg,a,ha,hl,hf⟩
    exact ⟨(hGap n).mpr hg,a,ha,hl,(hF a ha n).mpr hf⟩

theorem Window.approx_periodic (W : Window) (k : ℕ) : RPeriodic W.period (W.approx k) := by
  have h : ∀ j ∈ W.keys, RPeriodic W.period (W.cylinder k j) :=
    fun j hj => (W.cylinder_periodic k j).of_dvd (Finset.dvd_prod_of_mem _ hj)
  intro n
  exact ⟨fun ⟨j,hj,hP⟩ => ⟨j,hj,(h j hj n).mp hP⟩,
    fun ⟨j,hj,hP⟩ => ⟨j,hj,(h j hj n).mpr hP⟩⟩

theorem Window.approx_implies_separated_or_exception (W : Window) {n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) (ha : W.approx k n) : Separated n k ∨ W.exception n := by
  obtain ⟨j,hj,_hg,a,ha,hL,hF⟩ := ha
  have hA : W.m j n = a := (primeFiber_iff_primePart _ _ _ (W.small_prime j hj) hn).mp hF
  obtain ⟨hSplit,hC⟩ := prime_part_split (W.small j) n (W.small_prime j hj) hn
  change W.m j n*W.q j n = n at hSplit
  change Nat.Coprime (W.m j n) (W.q j n) at hC
  by_cases hq : 1 < W.q j n
  · apply Or.inl
    rw [← hSplit]
    exact layered_extend_separated _ _ k hq hk hC (hA.symm ▸ hL)
  · apply Or.inr
    have hq' : 0 < W.q j n := primePart_pos _ _ (other_prime _ _)
    have hq1 : W.q j n = 1 := by omega
    rw [hq1,mul_one,hA] at hSplit
    have hb : W.bound j ≤ W.largestBound := Finset.le_sup hj
    exact Or.inl (hSplit.symm ▸ ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hb))

theorem Window.layered_implies_approx_or_exception (W : Window) {n k : ℕ}
    (hn : 0 < n) (hL : Layered n k) : W.approx k n ∨ W.exception n := by
  classical
  by_cases hE : W.exception n
  · exact Or.inr hE
  · apply Or.inl
    have hG : ∃ j ∈ W.keys, PrimeGap (W.gap j) n := by
      by_contra! h
      exact hE (Or.inr (Or.inl (fun ⟨j,hj,hg⟩ => h j hj hg)))
    obtain ⟨j,hj,hg⟩ := hG
    have hSm : W.m j n ≤ W.bound j := by
      by_contra! h
      exact hE (Or.inr (Or.inr ⟨j,hj,Or.inl ⟨hg,h⟩⟩))
    have hThin : sigma (W.m j n)*(sigma (W.q j n)-W.q j n) < W.q j n := by
      by_contra h
      exact hE (Or.inr (Or.inr ⟨j,hj,Or.inr ⟨hg,hSm,h⟩⟩))
    obtain ⟨hSplit,hC⟩ := prime_part_split (W.small j) n (W.small_prime j hj) hn
    change W.m j n*W.q j n = n at hSplit
    change Nat.Coprime (W.m j n) (W.q j n) at hC
    have hm : 0 < W.m j n := primePart_pos _ _ (W.small_prime j hj)
    have hq : 0 < W.q j n := primePart_pos _ _ (other_prime _ _)
    have hProduct : Layered (W.m j n * W.q j n) k := by rw [hSplit]; exact hL
    have hM := layered_descend _ _ k hm hq hC hThin hProduct
    exact ⟨j,hj,hg,W.m j n,Finset.mem_range.mpr (Nat.lt_succ_of_le hSm),hM,
      (primeFiber_iff_primePart _ _ _ (W.small_prime j hj) hn).mpr rfl⟩

/-- Exact finite union bound before any arithmetic probability estimate. -/
theorem cutoff_index_union (T : Finset ℕ) (E : ℕ → ℕ → Prop) (X : ℕ) :
    cutoffFraction (fun n => ∃ j ∈ T, E j n) X ≤ ∑ j ∈ T, cutoffFraction (E j) X := by
  classical
  have hS : cut X (fun n => ∃ j ∈ T, E j n) ⊆ T.biUnion (fun j => cut X (E j)) := by
    intro n hn
    obtain ⟨hx,j,hj,he⟩ := mem_cut.mp hn
    exact Finset.mem_biUnion.mpr ⟨j,hj,mem_cut.mpr ⟨hx,he⟩⟩
  have hC := (Finset.card_le_card hS).trans (Finset.card_biUnion_le (s:=T) (t:=fun j => cut X (E j)))
  simp only [cutoffFraction,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)

theorem cutoff_bounded_index (B X : ℕ) :
    cutoffFraction (fun n => n ≤ B) X ≤ (B : ℝ)/X := by
  have hS : cut X (fun n => n ≤ B) ⊆ Finset.Icc 1 B := by
    intro n hn
    obtain ⟨⟨h₁,_⟩,h₂⟩ := mem_cut.mp hn
    exact Finset.mem_Icc.mpr ⟨h₁,h₂⟩
  have hC : (cut X (fun n => n ≤ B)).card ≤ B := by simpa using Finset.card_le_card hS
  unfold cutoffFraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)

theorem Window.exception_cutoff_le (W : Window) (X : ℕ) :
    cutoffFraction W.exception X ≤ (W.largestBound : ℝ)/X +
      cutoffFraction W.noGap X +
      ∑ j ∈ W.keys, (cutoffFraction (W.bigPart j) X + cutoffFraction (W.thickTail j) X) := by
  have hExc := cutoff_union_le (X:=X) (A:=W.exception)
    (B:=fun n => n ≤ W.largestBound)
    (C:=fun n => W.noGap n ∨ ∃ j ∈ W.keys, W.bigPart j n ∨ W.thickTail j n)
    (fun _ _ h => h)
  have hRest := cutoff_union_le (X:=X)
    (A:=fun n => W.noGap n ∨ ∃ j ∈ W.keys, W.bigPart j n ∨ W.thickTail j n)
    (B:=W.noGap) (C:=fun n => ∃ j ∈ W.keys, W.bigPart j n ∨ W.thickTail j n) (fun _ _ h => h)
  have hTail := cutoff_index_union W.keys (fun j n => W.bigPart j n ∨ W.thickTail j n) X
  have hEach : (∑ j ∈ W.keys, cutoffFraction (fun n => W.bigPart j n ∨ W.thickTail j n) X) ≤
      ∑ j ∈ W.keys, (cutoffFraction (W.bigPart j) X + cutoffFraction (W.thickTail j) X) := by
    exact Finset.sum_le_sum fun j _ => cutoff_union_le (X:=X) (fun _ _ h => h)
  linarith [cutoff_bounded_index W.largestBound X]

/-- The outstanding analytic premise expressed in cutoff language. It
requires finding arbitrarily good finite windows of exact prime-gap and
prime-valuation tests. This package does not prove this premise. -/
def AnalyticWindows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W : Window,
    ∀ᶠ X : ℕ in atTop, cutoffFraction W.exception X < ε

theorem sandwichFromWindows (k : ℕ) (hk : 2 ≤ k) (h : AnalyticWindows) :
    SandwichPremise (fun n => Layered n k) (fun n => Separated n k) := by
  intro ε hε
  obtain ⟨W,hW⟩ := h ε hε
  exact ⟨W.approx k,W.exception,W.period,W.period_pos,W.approx_periodic k,
    fun _ hn ha => W.approx_implies_separated_or_exception hn hk ha,
    fun _ hn hL => W.layered_implies_approx_or_exception hn hL,hW⟩

theorem layered_density_if_analytic_windows (k : ℕ) (hk : 2 ≤ k) (h : AnalyticWindows) :
    ∃ d : ℝ, Tendsto (cutoffFraction (fun n => Layered n k)) atTop (𝓝 d) ∧
      Tendsto (cutoffFraction (fun n => Separated n k)) atTop (𝓝 d) ∧
      Tendsto (cutoffFraction (fun n => Layered n k ∧ ¬ Separated n k)) atTop (𝓝 0) :=
  common_density_of_sandwich_approx _ _ (fun _ _ hs => separated_layered hs) (sandwichFromWindows k hk h)

theorem layered_density_on_periodic_if_analytic_windows (k : ℕ) (hk : 2 ≤ k) (h : AnalyticWindows)
    (C : ℕ → Prop) (r : ℕ) (hr : 0 < r) (hC : RPeriodic r C) :
    ∃ d : ℝ, Tendsto (cutoffFraction (fun n => Layered n k ∧ C n)) atTop (𝓝 d) ∧
      Tendsto (cutoffFraction (fun n => Separated n k ∧ C n)) atTop (𝓝 d) ∧
      Tendsto (cutoffFraction (fun n => (Layered n k ∧ C n) ∧ ¬ (Separated n k ∧ C n))) atTop (𝓝 0) :=
  common_density_of_sandwich_approx _ _ (fun _ _ h => ⟨separated_layered h.1,h.2⟩)
    (sandwich_inter_periodic hr hC (sandwichFromWindows k hk h))

end DivisorLayer

#print axioms DivisorLayer.Window.approx_periodic
#print axioms DivisorLayer.Window.approx_implies_separated_or_exception
#print axioms DivisorLayer.Window.layered_implies_approx_or_exception
#print axioms DivisorLayer.layered_density_if_analytic_windows
#print axioms DivisorLayer.layered_density_on_periodic_if_analytic_windows

#print axioms DivisorLayer.Window.exception_cutoff_le

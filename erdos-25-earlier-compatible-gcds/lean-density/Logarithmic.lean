import Limit
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter
open scoped Topology BigOperators
namespace EarlierGCD

noncomputable section

def recip (i : ℕ) : ℝ := 1 / ((i : ℝ)+1)

def Hsum (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, recip i

theorem log_step_upper (i : ℕ) :
    Real.log ((i : ℝ)+2) - Real.log ((i : ℝ)+1) ≤ recip i := by
  have h1 : (0:ℝ) < i+1 := by positivity
  have h2 : (0:ℝ) < i+2 := by positivity
  rw [← Real.log_div h2.ne' h1.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  unfold recip
  have hE : ((i : ℝ)+2)/((i : ℝ)+1)-1 = 1/((i : ℝ)+1) := by field_simp; ring
  rwa [hE] at h

theorem log_step_lower (i : ℕ) :
    recip (i+1) ≤ Real.log ((i : ℝ)+2) - Real.log ((i : ℝ)+1) := by
  have h1 : (0:ℝ) < i+1 := by positivity
  have h2 : (0:ℝ) < i+2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h
  unfold recip
  have hE : ((i : ℝ)+1)/((i : ℝ)+2)-1 = -(1/((i : ℝ)+2)) := by field_simp; ring
  rw [hE] at h
  push_cast
  rw [show (i:ℝ)+1+1=(i:ℝ)+2 by ring]
  linarith

theorem harmonic_lower (N : ℕ) : Real.log ((N:ℝ)+1) ≤ Hsum N := by
  induction N with
  | zero => simp [Hsum]
  | succ N ih =>
    unfold Hsum at *
    rw [Finset.sum_range_succ]
    push_cast
    rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring]
    linarith [log_step_upper N]

theorem harmonic_upper (N : ℕ) : Hsum N ≤ 1 + Real.log (N:ℝ) := by
  cases N with
  | zero => simp [Hsum]
  | succ N =>
    induction N with
    | zero => simp [Hsum,recip]
    | succ N ih =>
      unfold Hsum at *
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring]
      linarith [log_step_lower N]

theorem harmonic_near_log (N : ℕ) (hN : 0 < N) :
    |Hsum N - Real.log (N:ℝ)| ≤ 1 := by
  have h1 := harmonic_upper N
  have h2 := harmonic_lower N
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have h3 := Real.log_le_log hN' (show (N:ℝ) ≤ (N:ℝ)+1 by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def weighted (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, recip i * f i

def runningSum (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, f i

theorem recip_diff_nonneg (i : ℕ) : 0 ≤ recip i-recip (i+1) := by
  unfold recip
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

theorem weighted_abel (f : ℕ → ℝ) (N : ℕ) :
    weighted f N = recip (N-1)*runningSum f N +
      ∑ i ∈ Finset.range (N-1), (recip i-recip (i+1))*runningSum f (i+1) := by
  have h := Finset.sum_range_by_parts recip f N
  unfold weighted
  simp only [smul_eq_mul] at h
  rw [h,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold runningSum
  ring

theorem recip_diff_sum (N : ℕ) (_hN : 0 < N) :
    (∑ i ∈ Finset.range (N-1), (recip i-recip (i+1))) = 1-recip (N-1) := by
  have h (k : ℕ) : (∑ i ∈ Finset.range k, (recip i-recip (i+1))) = 1-recip k := by
    induction k with
    | zero => simp [recip]
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  exact h _

theorem weighted_error (g : ℕ → ℝ) (C δ : ℝ) (N : ℕ)
    (hN : 0 < N) (h : ∀ n, |runningSum g n| ≤ C+δ*n) :
    |weighted g N| ≤ C+δ*Hsum N := by
  have hPos : 0 ≤ recip (N-1) := by unfold recip; positivity
  rw [weighted_abel]
  calc
    _ ≤ |recip (N-1)*runningSum g N| +
        ∑ i ∈ Finset.range (N-1), |(recip i-recip (i+1))*runningSum g (i+1)| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ recip (N-1)*(C+δ*N) +
        ∑ i ∈ Finset.range (N-1), (recip i-recip (i+1))*(C+δ*(i+1 : ℕ)) := by
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg hPos]
        exact mul_le_mul_of_nonneg_left (h N) hPos
      · apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (recip_diff_nonneg i)]
        exact mul_le_mul_of_nonneg_left (h (i+1)) (recip_diff_nonneg i)
    _ = _ := by
      have hOne := weighted_abel (fun _ => (1:ℝ)) N
      simp only [weighted,runningSum,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hOne
      conv_rhs => rw [Hsum, hOne]
      simp only [mul_add,Finset.sum_add_distrib]
      simp_rw [mul_left_comm _ δ]
      rw [← Finset.mul_sum]
      rw [show (∑ i ∈ Finset.range (N-1), (recip i-recip (i+1))*C) =
        C*(1-recip (N-1)) by simp_rw [mul_comm _ C]; rw [← Finset.mul_sum,recip_diff_sum N hN]]
      ring


theorem runningSum_centered (f : ℕ → ℝ) (β : ℝ) (N : ℕ) :
    runningSum (fun i => f i-β) N = runningSum f N - (N : ℝ)*β := by
  simp [runningSum,Finset.sum_sub_distrib,nsmul_eq_mul]

theorem weighted_centered (f : ℕ → ℝ) (β : ℝ) (N : ℕ) :
    weighted (fun i => f i-β) N = weighted f N - β*Hsum N := by
  simp [weighted,Hsum,mul_sub,Finset.sum_sub_distrib,mul_comm,Finset.mul_sum]

theorem runningSum_error_global (f : ℕ → ℝ) (β δ : ℝ) (hδ : 0 < δ)
    (hf : Tendsto (fun n : ℕ => runningSum f n/(n : ℝ)) atTop (𝓝 β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |runningSum (fun i => f i-β) n| ≤ C+δ*n := by
  have hEv : ∀ᶠ n : ℕ in atTop, dist (runningSum f n/(n:ℝ)) β < δ := (Metric.tendsto_nhds.mp hf) δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let C := ∑ j ∈ Finset.range N, |runningSum (fun i => f i-β) j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hC,fun n => ?_⟩
  by_cases hne : n=0
  · simpa [hne,runningSum] using hC
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hne
  by_cases hn : N ≤ n
  · have h := hN n hn
    rw [Real.dist_eq] at h
    have he : runningSum f n/(n:ℝ)-β = runningSum (fun i => f i-β) n/(n:ℝ) := by
      rw [runningSum_centered]
      field_simp
    rw [he,abs_div,abs_of_pos hn',div_lt_iff₀ hn'] at h
    linarith
  · have hLe : |runningSum (fun i => f i-β) n| ≤ C :=
      Finset.single_le_sum (s := Finset.range N)
        (f := fun j => |runningSum (fun i => f i-β) j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact hLe.trans (le_add_of_nonneg_right (by positivity))

/-- Discrete Abel summation: convergence of Cesàro means implies convergence
of logarithmically weighted means to the same limit. -/
theorem tendsto_log_weighted_of_cesaro (f : ℕ → ℝ) (β : ℝ)
    (hf : Tendsto (fun n : ℕ => runningSum f n/(n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => weighted f n/Real.log (n : ℝ)) atTop (𝓝 β) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hBound⟩ := runningSum_error_global f β δ hδ hf
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun n : ℕ => (C+|β|)/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hE : ∀ᶠ n : ℕ in atTop, (C+|β|)/Real.log (n:ℝ) < ε/2 :=
    (tendsto_order.mp hfrac).2 _ (by positivity)
  filter_upwards [hE,tendsto_atTop.mp hlog 1,eventually_ge_atTop (1:ℕ)] with n hn hLg hN
  have hn0 : 0 < n := hN
  have hp : (0:ℝ) < Real.log (n:ℝ) := by linarith
  have hH : Hsum n/Real.log (n:ℝ) ≤ 2 := by
    rw [div_le_iff₀ hp]
    linarith [harmonic_upper n]
  have hW := weighted_error (fun i => f i-β) C δ n hn0 hBound
  have hClose := harmonic_near_log n hn0
  have hNew : |weighted f n - β*Real.log (n:ℝ)| ≤ C+δ*Hsum n+|β| := by
    have hh : weighted f n - β*Real.log (n:ℝ) =
      weighted (fun i => f i-β) n + β*(Hsum n-Real.log (n:ℝ)) := by
      rw [weighted_centered]
      ring
    rw [hh]
    apply (abs_add_le _ _).trans
    apply add_le_add hW
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hClose (abs_nonneg β)
  rw [Real.dist_eq]
  have hh : weighted f n/Real.log (n:ℝ)-β =
    (weighted f n - β*Real.log (n:ℝ))/Real.log (n:ℝ) := by field_simp
  rw [hh,abs_div,abs_of_pos hp]
  calc
    _ ≤ (C+δ*Hsum n+|β|)/Real.log (n:ℝ) := div_le_div_of_nonneg_right hNew hp.le
    _ = (C+|β|)/Real.log (n:ℝ) + δ*(Hsum n/Real.log (n:ℝ)) := by ring
    _ ≤ (C+|β|)/Real.log (n:ℝ) + δ*2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hH hδ.le) _
    _ < ε := by dsimp [δ]; linarith

def seqIndicator (E : ℕ → Prop) (i : ℕ) : ℝ := by
  classical
  exact if E (i+1) then 1 else 0

def countPositive (E : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter E

theorem runningSum_indicator (E : ℕ → Prop) (X : ℕ) :
    runningSum (seqIndicator E) X = (countPositive E X).card := by
  classical
  unfold runningSum seqIndicator
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => if E i then (1:ℝ) else 0) 0 X (c := 1)]
  simp only [Nat.zero_add,Finset.Ico_add_one_right_eq_Icc,← Finset.sum_filter]
  simp only [countPositive,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem weighted_indicator (E : ℕ → Prop) (X : ℕ) :
    weighted (seqIndicator E) X = ∑ n ∈ countPositive E X, (1/(n : ℝ)) := by
  classical
  unfold weighted seqIndicator
  simp only [mul_ite,mul_one,mul_zero,recip,← Nat.cast_add_one]
  rw [Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun n : ℕ => if E n then (1/(n : ℝ)) else 0) 0 X (c := 1)]
  simp only [Nat.zero_add,Finset.Ico_add_one_right_eq_Icc,← Finset.sum_filter,countPositive]

theorem natural_density_implies_log_density (E : ℕ → Prop) (β : ℝ)
    (h : Tendsto (fun X : ℕ => ((countPositive E X).card : ℝ)/X) atTop (𝓝 β)) :
    Tendsto (fun X : ℕ => (∑ n ∈ countPositive E X, 1/(n : ℝ))/Real.log (X:ℝ))
      atTop (𝓝 β) := by
  have h' : Tendsto (fun X : ℕ => runningSum (seqIndicator E) X / (X : ℝ)) atTop (𝓝 β) := by
    simpa only [runningSum_indicator] using h
  simpa only [weighted_indicator] using tendsto_log_weighted_of_cesaro (seqIndicator E) β h'

theorem ordered_gcd_complement_log_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X \ deletedBy q a I X, 1/(n : ℝ)) /
      Real.log (X:ℝ)) atTop (𝓝 (1-footSup q a I)) := by
  let E : ℕ → Prop := fun n => ¬ ∃ i ∈ I, Eligible (q i) (a i) n
  have he (X : ℕ) : countPositive E X = (Finset.Icc 1 X) \ deletedBy q a I X := by
    classical
    ext n
    simp only [countPositive,Finset.mem_filter,Finset.mem_Icc,Finset.mem_sdiff,mem_deletedBy,E]
    constructor
    · rintro ⟨hH,hE⟩
      exact ⟨hH,fun h => hE h.2⟩
    · rintro ⟨hH,hE⟩
      exact ⟨hH,fun h => hE ⟨hH,h⟩⟩
  have ht : Tendsto (fun X : ℕ => ((countPositive E X).card : ℝ)/X) atTop (𝓝 (1-footSup q a I)) := by
    simp only [he]
    exact ordered_gcd_complement_natural_density q a I K hq hK
  simpa only [he] using natural_density_implies_log_density E _ ht

end

end EarlierGCD

#print axioms EarlierGCD.weighted_error
#print axioms EarlierGCD.tendsto_log_weighted_of_cesaro
#print axioms EarlierGCD.natural_density_implies_log_density
#print axioms EarlierGCD.ordered_gcd_complement_log_density

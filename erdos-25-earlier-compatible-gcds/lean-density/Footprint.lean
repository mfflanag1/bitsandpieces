import Period
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Order.Field

open scoped BigOperators
namespace EarlierGCD

theorem mem_footprint {q a : ℕ → ℕ} {L N n : ℕ} :
    n ∈ footprint q a L N ↔ n < L ∧ ∃ i < N, n ≡ a i [MOD q i] := by
  classical
  simp [footprint]

theorem footprint_subset (q a : ℕ → ℕ) (L N : ℕ) :
    footprint q a L N ⊆ Finset.range L :=
  fun _ hn => Finset.mem_range.mpr (mem_footprint.mp hn).1

theorem footprint_mod (q a : ℕ → ℕ) (P L N n : ℕ) (hP : 0 < P)
    (hD : ∀ i < N, q i ∣ P) (hn : n < L) :
    n % P ∈ footprint q a P N ↔ n ∈ footprint q a L N := by
  have he : n%P ≡ n [MOD P] := by simp [Nat.ModEq]
  rw [mem_footprint,mem_footprint]
  constructor
  · rintro ⟨_,i,hi,ha⟩
    exact ⟨hn,i,hi,(he.of_dvd (hD i hi)).symm.trans ha⟩
  · rintro ⟨_,i,hi,ha⟩
    exact ⟨Nat.mod_lt n hP,i,hi,(he.of_dvd (hD i hi)).trans ha⟩

theorem footprint_card_scale (q a : ℕ → ℕ) (P L N : ℕ) (hP : 0 < P)
    (hD : ∀ i < N, q i ∣ P) (hPL : P ∣ L) :
    (footprint q a L N).card = (footprint q a P N).card * (L/P) := by
  classical
  let S := footprint q a L N
  let T := footprint q a P N
  have hMap : ∀ n ∈ S, n % P ∈ T := by
    intro n hn
    exact (footprint_mod q a P L N n hP hD (mem_footprint.mp hn).1).mpr hn
  have hSplit : S.card = ∑ b ∈ T, (S.filter fun n => n % P = b).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_true_of_mem hMap).symm
  rw [hSplit]
  calc
    _ = ∑ _b ∈ T, L/P := by
      apply Finset.sum_congr rfl
      intro b hb
      have hbL := (mem_footprint.mp hb).1
      have hEq : (S.filter fun n => n % P = b) = residueSet L P b := by
        ext n
        rw [Finset.mem_filter,mem_residueSet]
        constructor
        · rintro ⟨hn,hnb⟩
          refine ⟨(mem_footprint.mp hn).1,?_⟩
          simpa [Nat.ModEq,Nat.mod_eq_of_lt hbL] using hnb
        · rintro ⟨hn,he⟩
          have hnb : n % P = b := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hbL] using he
          exact ⟨(footprint_mod q a P L N n hP hD hn).mp (hnb.symm ▸ hb),hnb⟩
      rw [hEq,residueSet_card _ _ _ hP hPL]
    _ = _ := by simp [T]

theorem footprint_fraction_scale (q a : ℕ → ℕ) (P L N : ℕ) (hP : 0 < P) (hL : 0 < L)
    (hD : ∀ i < N, q i ∣ P) (hPL : P ∣ L) :
    ((footprint q a L N).card : ℝ)/L = ((footprint q a P N).card : ℝ)/P := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  rw [div_eq_div_iff hl.ne' hp.ne']
  have hEq : (footprint q a L N).card * P = (footprint q a P N).card * L := by
    rw [footprint_card_scale q a P L N hP hD hPL,mul_assoc,Nat.div_mul_cancel hPL]
  exact_mod_cast hEq

theorem footprint_period_independent (q a : ℕ → ℕ) (P L N : ℕ)
    (hP : 0 < P) (hL : 0 < L) (hDP : ∀ i < N, q i ∣ P) (hDL : ∀ i < N, q i ∣ L) :
    ((footprint q a L N).card : ℝ)/L = ((footprint q a P N).card : ℝ)/P := by
  have hPos := Nat.mul_pos hP hL
  have h1 := footprint_fraction_scale q a P (P*L) N hP hPos hDP (dvd_mul_right _ _)
  have h2 := footprint_fraction_scale q a L (P*L) N hL hPos hDL (dvd_mul_left _ _)
  exact h2.symm.trans h1


theorem footprint_mono (q a : ℕ → ℕ) (N : ℕ) {V W : ℕ} (h : V ≤ W) :
    footprint q a V N ⊆ footprint q a W N := by
  intro n hn
  obtain ⟨hn,hC⟩ := mem_footprint.mp hn
  exact mem_footprint.mpr ⟨hn.trans_le h,hC⟩

theorem footprint_error (q a : ℕ → ℕ) (P X N : ℕ) (hP : 0 < P)
    (hDP : ∀ i < N, q i ∣ P) :
    let β : ℝ := (footprint q a P N).card / (P : ℝ)
    |(footprint q a X N).card - β*X| ≤ (P : ℝ) := by
  dsimp
  let S := (footprint q a P N).card
  let β : ℝ := S/(P : ℝ)
  let t := X/P
  have hd : P*t ≤ X := Nat.mul_div_le _ _
  have hu : X ≤ P*(t+1) := by
    have h1 := Nat.mod_add_div X P
    have h2 := Nat.mod_lt X hP
    change X ≤ P*(X/P+1)
    rw [Nat.mul_succ]
    omega
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hS : S ≤ P := by simpa [S] using Finset.card_le_card (footprint_subset q a P N)
  have hS' : (S : ℝ) ≤ P := by exact_mod_cast hS
  have hβP : β*(P : ℝ) = S := by dsimp [β]; exact div_mul_cancel₀ _ hP'.ne'
  have hB0 : S*t ≤ (footprint q a X N).card := by
    have hx := Finset.card_le_card (footprint_mono q a N hd)
    rw [footprint_card_scale q a P (P*t) N hP hDP (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hP] at hx
    exact hx
  have hB1 : (footprint q a X N).card ≤ S*(t+1) := by
    have hx := Finset.card_le_card (footprint_mono q a N hu)
    rw [footprint_card_scale q a P (P*(t+1)) N hP hDP (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hP] at hx
    exact hx
  have hd' : (P : ℝ)*t ≤ X := by exact_mod_cast hd
  have hu' : (X : ℝ) ≤ (P : ℝ)*((t : ℝ)+1) := by exact_mod_cast hu
  have h0 : (S : ℝ)*t ≤ (footprint q a X N).card := by exact_mod_cast hB0
  have h1 : ((footprint q a X N).card : ℝ) ≤ (S : ℝ)*((t : ℝ)+1) := by exact_mod_cast hB1
  have hlow := mul_le_mul_of_nonneg_left hd' hβ
  have hup := mul_le_mul_of_nonneg_left hu' hβ
  rw [← mul_assoc,hβP] at hlow hup
  change |(footprint q a X N).card - β*X| ≤ (P : ℝ)
  apply abs_le.mpr
  constructor <;> linarith

def activationLimit (q : ℕ → ℕ) (N : ℕ) : ℕ := (∑ i ∈ Finset.range N, q i) + 1

theorem deleted_card_bounds (q a : ℕ → ℕ) (X N : ℕ) :
    (deleted q a X N).card ≤ (footprint q a (X+1) N).card ∧
    (footprint q a (X+1) N).card ≤ (deleted q a X N).card + activationLimit q N := by
  classical
  constructor
  · apply Finset.card_le_card
    intro n hn
    simp only [deleted,Finset.mem_filter,Finset.mem_Icc] at hn
    exact mem_footprint.mpr ⟨by omega,by obtain ⟨i,hi,_,h⟩ := hn.2; exact ⟨i,hi,h⟩⟩
  · have hS : footprint q a (X+1) N ⊆ (deleted q a X N) ∪ Finset.range (activationLimit q N) := by
      intro n hn
      obtain ⟨hn,i,hi,hC⟩ := mem_footprint.mp hn
      by_cases hlim : n < activationLimit q N
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr hlim)
      · have hq : q i ≤ ∑ j ∈ Finset.range N, q j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_range.mpr hi)
        unfold activationLimit at hlim
        apply Finset.mem_union_left
        simp only [deleted,Finset.mem_filter,Finset.mem_Icc]
        exact ⟨⟨by omega,by omega⟩, i,hi,by omega,hC⟩
    have hc := Finset.card_union_le (deleted q a X N) (Finset.range (activationLimit q N))
    rw [Finset.card_range] at hc
    exact (Finset.card_le_card hS).trans hc

theorem deleted_error (q a : ℕ → ℕ) (P X N : ℕ) (hP : 0 < P)
    (hDP : ∀ i < N, q i ∣ P) :
    let β : ℝ := (footprint q a P N).card / (P : ℝ)
    |(deleted q a X N).card - β*X| ≤ (P + activationLimit q N + 1 : ℝ) := by
  dsimp
  let β : ℝ := (footprint q a P N).card / (P : ℝ)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    apply (div_le_iff₀ hP').mpr
    rw [one_mul]
    exact_mod_cast (show (footprint q a P N).card ≤ P by
      simpa using Finset.card_le_card (footprint_subset q a P N))
  have hF := footprint_error q a P (X+1) N hP hDP
  change |((footprint q a (X+1) N).card : ℝ) - β * ((X+1 : ℕ) : ℝ)| ≤ (P : ℝ) at hF
  rw [Nat.cast_add,Nat.cast_one] at hF
  have ⟨h0,h1⟩ := deleted_card_bounds q a X N
  have h2 : ((deleted q a X N).card : ℝ) ≤ (footprint q a (X+1) N).card := by exact_mod_cast h0
  have h3 : ((footprint q a (X+1) N).card : ℝ) ≤ (deleted q a X N).card + activationLimit q N := by exact_mod_cast h1
  obtain ⟨hLo,hHi⟩ := abs_le.mp hF
  change |(deleted q a X N).card - β*X| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩


open Filter
open scoped Topology

/-- Natural density of the actual finite delayed integer union equals the
exact residue footprint on any common period. -/
theorem finite_prefix_natural_density (q a : ℕ → ℕ) (P N : ℕ) (hP : 0 < P)
    (hDP : ∀ i < N, q i ∣ P) :
    Tendsto (fun X : ℕ => ((deleted q a X N).card : ℝ) / (X : ℝ)) atTop
      (𝓝 (((footprint q a P N).card : ℝ) / (P : ℝ))) := by
  let β : ℝ := (footprint q a P N).card / (P : ℝ)
  let C : ℝ := (P + activationLimit q N + 1 : ℝ)
  let f : ℕ → ℝ := fun X => (deleted q a X N).card / (X : ℝ)
  have hC : Tendsto (fun X : ℕ => C/(X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : ∀ᶠ X : ℕ in atTop, ‖f X - β‖ ≤ C/(X : ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hXp : (0 : ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt hX)
    rw [Real.norm_eq_abs]
    have hf : f X - β = ((deleted q a X N).card - β*X) / (X : ℝ) := by
      dsimp [f]
      field_simp
    rw [hf,abs_div,abs_of_pos hXp]
    exact div_le_div_of_nonneg_right (deleted_error q a P X N hP hDP) hXp.le
  have ht : Tendsto (fun X : ℕ => f X - β) atTop (𝓝 0) := squeeze_zero_norm' he hC
  have hA := ht.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => β) atTop (𝓝 β))
  simpa [f,β] using hA

end EarlierGCD

#print axioms EarlierGCD.footprint_card_scale
#print axioms EarlierGCD.footprint_period_independent
#print axioms EarlierGCD.deleted_error
#print axioms EarlierGCD.finite_prefix_natural_density


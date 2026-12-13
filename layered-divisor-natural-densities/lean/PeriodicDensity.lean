import ExactDivisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Continuity

open Filter
open scoped BigOperators Topology
namespace DivisorLayer

noncomputable def residueSet (L q a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range L).filter fun n => n ≡ a [MOD q]

theorem mem_residueSet {L q a n : ℕ} :
    n ∈ residueSet L q a ↔ n < L ∧ n ≡ a [MOD q] := by
  classical
  simp [residueSet]

theorem residueSet_card (L q a : ℕ) (hq : 0 < q) (hD : q ∣ L) :
    (residueSet L q a).card = L/q := by
  classical
  let r := a % q
  have hr : r < q := Nat.mod_lt _ hq
  have hL : q*(L/q) = L := Nat.mul_div_cancel' hD
  rw [← Finset.card_range (L/q)]
  refine Finset.card_nbij' (fun n => n/q) (fun t => r+q*t) ?_ ?_ ?_ ?_
  · intro n hn
    have h := (mem_residueSet.mp hn).1
    rw [Finset.mem_coe,Finset.mem_range]
    by_contra! hh
    have hM := Nat.mul_le_mul_left q hh
    rw [hL] at hM
    exact (not_le_of_gt h) (hM.trans (Nat.mul_div_le n q))
  · intro t ht
    rw [Finset.mem_coe,Finset.mem_range] at ht
    apply mem_residueSet.mpr
    constructor
    · have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at h
      change r + q*t < L
      omega
    · change (r+q*t)%q = a%q
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      exact Nat.mod_mod _ _
  · intro n hn
    have hm := (mem_residueSet.mp hn).2
    change n % q = a % q at hm
    change r+q*(n/q) = n
    rw [show r = n%q from hm.symm]
    exact Nat.mod_add_div n q
  · intro t _
    change (r+q*t)/q = t
    rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hr,zero_add]

noncomputable def slice (L : ℕ) (E : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range L).filter E

theorem mem_slice {L : ℕ} {E : ℕ → Prop} {n : ℕ} :
    n ∈ slice L E ↔ n < L ∧ E n := by
  classical
  simp [slice]

def RPeriodic (P : ℕ) (E : ℕ → Prop) : Prop := ∀ n, E (n % P) ↔ E n

theorem slice_card_scale {E : ℕ → Prop} {P L : ℕ} (hP : 0 < P)
    (he : RPeriodic P E) (hPL : P ∣ L) :
    (slice L E).card = (slice P E).card * (L/P) := by
  classical
  have hMap : ∀ n ∈ slice L E, n % P ∈ slice P E := by
    intro n hn
    exact mem_slice.mpr ⟨Nat.mod_lt _ hP,(he _).mpr (mem_slice.mp hn).2⟩
  have hSplit : (slice L E).card = ∑ b ∈ slice P E, ((slice L E).filter fun n => n % P = b).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_true_of_mem hMap).symm
  rw [hSplit]
  calc
    _ = ∑ _b ∈ slice P E, L/P := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbP,hbE⟩ := mem_slice.mp hb
      have hx : ((slice L E).filter fun n => n % P = b) = residueSet L P b := by
        ext n
        simp only [Finset.mem_filter,mem_slice,mem_residueSet,Nat.ModEq,Nat.mod_eq_of_lt hbP]
        constructor
        · rintro ⟨⟨hn,_⟩,hnB⟩
          exact ⟨hn,hnB⟩
        · rintro ⟨hn,hnB⟩
          exact ⟨⟨hn,(he n).mp (hnB.symm ▸ hbE)⟩,hnB⟩
      rw [hx,residueSet_card _ _ _ hP hPL]
    _ = _ := by simp

noncomputable def fraction (L : ℕ) (E : ℕ → Prop) : ℝ := (slice L E).card / (L : ℝ)

theorem fraction_nonneg (L : ℕ) (E : ℕ → Prop) : 0 ≤ fraction L E := by
  unfold fraction
  positivity

theorem fraction_le_one (L : ℕ) (E : ℕ → Prop) : fraction L E ≤ 1 := by
  classical
  by_cases hL : L = 0
  · simp [fraction,hL]
  have hL' : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  unfold fraction
  apply (div_le_iff₀ hL').mpr
  rw [one_mul]
  exact_mod_cast (show (slice L E).card ≤ L by
    have hS : slice L E ⊆ Finset.range L := fun _ hn => Finset.mem_range.mpr (mem_slice.mp hn).1
    simpa using Finset.card_le_card hS)

theorem fraction_scale {E : ℕ → Prop} {P L : ℕ} (hP : 0 < P) (hL : 0 < L)
    (hE : RPeriodic P E) (hPL : P ∣ L) : fraction L E = fraction P E := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  unfold fraction
  rw [div_eq_div_iff hl.ne' hp.ne']
  have hEq : (slice L E).card * P = (slice P E).card * L := by
    rw [slice_card_scale hP hE hPL,mul_assoc,Nat.div_mul_cancel hPL]
  exact_mod_cast hEq

theorem fraction_period_independent {E : ℕ → Prop} {P L : ℕ}
    (hP : 0 < P) (hL : 0 < L) (hEP : RPeriodic P E) (hEL : RPeriodic L E) :
    fraction L E = fraction P E :=
  (fraction_scale hL (Nat.mul_pos hP hL) hEL (dvd_mul_left _ _)).symm.trans
    (fraction_scale hP (Nat.mul_pos hP hL) hEP (dvd_mul_right _ _))



/-- Actual positive-integer cutoff, excluding zero and including X. -/
noncomputable def cut (X : ℕ) (E : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter E

theorem mem_cut {X : ℕ} {E : ℕ → Prop} {n : ℕ} :
    n ∈ cut X E ↔ (1 ≤ n ∧ n ≤ X) ∧ E n := by
  classical
  simp [cut]

noncomputable def cutoffFraction (E : ℕ → Prop) (X : ℕ) : ℝ := (cut X E).card / (X : ℝ)

theorem slice_mono (E : ℕ → Prop) {V W : ℕ} (h : V ≤ W) : slice V E ⊆ slice W E :=
  fun _ hn => let ⟨hn,he⟩ := mem_slice.mp hn; mem_slice.mpr ⟨hn.trans_le h,he⟩

theorem slice_error (E : ℕ → Prop) (P X : ℕ) (hP : 0 < P) (hE : RPeriodic P E) :
    |(slice X E).card - fraction P E * X| ≤ (P : ℝ) := by
  let S := (slice P E).card
  let b := fraction P E
  let t := X/P
  have hd : P*t ≤ X := Nat.mul_div_le _ _
  have hu : X ≤ P*(t+1) := by
    have hm := Nat.mod_add_div X P
    have hr := Nat.mod_lt X hP
    change X ≤ P*(X/P+1)
    rw [Nat.mul_succ]
    omega
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hb : 0 ≤ b := fraction_nonneg _ _
  have hS : S ≤ P := by
    have hx : slice P E ⊆ Finset.range P := fun _ hn => Finset.mem_range.mpr (mem_slice.mp hn).1
    simpa using Finset.card_le_card hx
  have hS' : (S : ℝ) ≤ P := by exact_mod_cast hS
  have hbP : b*(P : ℝ) = S := by
    dsimp [b,fraction,S]
    exact div_mul_cancel₀ _ hP'.ne'
  have hA : S*t ≤ (slice X E).card := by
    have hh := Finset.card_le_card (slice_mono E hd)
    rw [slice_card_scale hP hE (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hP] at hh
    exact hh
  have hB : (slice X E).card ≤ S*(t+1) := by
    have hh := Finset.card_le_card (slice_mono E hu)
    rw [slice_card_scale hP hE (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hP] at hh
    exact hh
  have hd' : (P : ℝ)*t ≤ X := by exact_mod_cast hd
  have hu' : (X : ℝ) ≤ (P : ℝ)*((t : ℝ)+1) := by exact_mod_cast hu
  have hA' : (S : ℝ)*t ≤ (slice X E).card := by exact_mod_cast hA
  have hB' : ((slice X E).card : ℝ) ≤ (S : ℝ)*((t : ℝ)+1) := by exact_mod_cast hB
  have hLow := mul_le_mul_of_nonneg_left hd' hb
  have hHigh := mul_le_mul_of_nonneg_left hu' hb
  rw [← mul_assoc,hbP] at hLow hHigh
  change |(slice X E).card-b*X| ≤ (P:ℝ)
  apply abs_le.mpr
  exact ⟨by linarith,by linarith⟩

theorem cut_card_bounds (E : ℕ → Prop) (X : ℕ) :
    (cut X E).card ≤ (slice (X+1) E).card ∧ (slice (X+1) E).card ≤ (cut X E).card+1 := by
  classical
  constructor
  · apply Finset.card_le_card
    intro n hn
    obtain ⟨⟨_,hn⟩,hE⟩ := mem_cut.mp hn
    exact mem_slice.mpr ⟨by omega,hE⟩
  · have hS : slice (X+1) E ⊆ insert 0 (cut X E) := by
      intro n hn
      obtain ⟨hh,hE⟩ := mem_slice.mp hn
      by_cases h0 : n=0
      · subst n
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_cut.mpr ⟨⟨by omega,by omega⟩,hE⟩)
    exact (Finset.card_le_card hS).trans (Finset.card_insert_le ..)

theorem cut_error (E : ℕ → Prop) (P X : ℕ) (hP : 0 < P) (h : RPeriodic P E) :
    |(cut X E).card - fraction P E * X| ≤ (P+1 : ℝ) := by
  have hc := cut_card_bounds E X
  have hf0 := fraction_nonneg P E
  have hf1 := fraction_le_one P E
  have hs := slice_error E P (X+1) hP h
  rw [Nat.cast_add,Nat.cast_one] at hs
  have h₁ : ((cut X E).card : ℝ) ≤ (slice (X+1) E).card := by exact_mod_cast hc.1
  have h₂ : ((slice (X+1) E).card : ℝ) ≤ (cut X E).card+1 := by exact_mod_cast hc.2
  obtain ⟨hL,hH⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem periodic_density (E : ℕ → Prop) (P : ℕ) (hP : 0 < P) (h : RPeriodic P E) :
    Tendsto (cutoffFraction E) atTop (𝓝 (fraction P E)) := by
  let b := fraction P E
  let C : ℝ := P+1
  have hC : Tendsto (fun X : ℕ => C/(X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : ∀ᶠ X : ℕ in atTop, ‖cutoffFraction E X - b‖ ≤ C/(X : ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hp : (0 : ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt hX)
    rw [Real.norm_eq_abs]
    have hf : cutoffFraction E X - b = ((cut X E).card - b*X) / (X : ℝ) := by
      unfold cutoffFraction
      field_simp
    rw [hf,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (cut_error E P X hP h) hp.le
  have ht : Tendsto (fun X : ℕ => cutoffFraction E X - b) atTop (𝓝 0) := squeeze_zero_norm' he hC
  simpa [b] using ht.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b))

theorem RPeriodic.of_dvd {E : ℕ → Prop} {P L : ℕ} (hE : RPeriodic P E) (hP : P ∣ L) :
    RPeriodic L E := by
  intro n
  calc
    E (n % L) ↔ E ((n % L) % P) := (hE _).symm
    _ ↔ E (n % P) := by rw [Nat.mod_mod_of_dvd n hP]
    _ ↔ E n := hE n

theorem RPeriodic.and {E F : ℕ → Prop} {P : ℕ} (hE : RPeriodic P E) (hF : RPeriodic P F) :
    RPeriodic P (fun n => E n ∧ F n) := fun n => and_congr (hE n) (hF n)

theorem RPeriodic.congr {E F : ℕ → Prop} {P : ℕ} (hE : RPeriodic P E) (h : ∀ n, E n ↔ F n) :
    RPeriodic P F := fun n => (h _).symm.trans ((hE n).trans (h n))

end DivisorLayer

#print axioms DivisorLayer.slice_card_scale
#print axioms DivisorLayer.cut_error
#print axioms DivisorLayer.periodic_density

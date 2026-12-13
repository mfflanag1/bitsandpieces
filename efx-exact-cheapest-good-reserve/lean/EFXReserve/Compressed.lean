import EFXReserve.Batch
import EFXReserve.Binary

open scoped BigOperators
namespace BitsAndPieces.EFXReserve
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Nonempty I]

/-- Number of nonnegative integer priorities b_i+t lying strictly below s. -/
noncomputable def below (b : I → ℝ) (s : ℕ) (i : I) : ℕ := ⌈(s : ℝ) - b i⌉₊

noncomputable def count (b : I → ℝ) (s : ℕ) : ℕ := ∑ i, below b s i

theorem below_iff_priority (b : I → ℝ) (s : ℕ) (i : I) (t : ℕ) :
    t < below b s i ↔ b i + (t : ℝ) < (s : ℝ) := by
  rw [below,Nat.lt_ceil]
  constructor <;> intro h <;> linarith

theorem next_priority_ge (b : I → ℝ) (s : ℕ) (i : I) :
    (s : ℝ) ≤ b i + (below b s i : ℝ) := by
  have h := Nat.le_ceil ((s : ℝ) - b i)
  change (s : ℝ) - b i ≤ (below b s i : ℝ) at h
  linarith

theorem below_monotone (b : I → ℝ) (i : I) : Monotone (fun s => below b s i) := by
  intro s t h
  exact Nat.ceil_mono (sub_le_sub_right (by exact_mod_cast h) _)

theorem below_step (b : I → ℝ) (s : ℕ) (i : I) :
    below b (s+1) i ≤ below b s i + 1 := by
  apply Nat.ceil_le.mpr
  have h := Nat.le_ceil ((s : ℝ) - b i)
  change (s : ℝ) - b i ≤ (below b s i : ℝ) at h
  simp only [Nat.cast_add,Nat.cast_one]
  linarith

theorem count_monotone (b : I → ℝ) : Monotone (count b) :=
  fun _ _ h => Finset.sum_le_sum (fun i _ => below_monotone b i h)

noncomputable def candidates (b : I → ℝ) (s : ℕ) : Finset I :=
  Finset.univ.filter (fun i => below b s i < below b (s+1) i)

theorem below_succ_eq (b : I → ℝ) (s : ℕ) (i : I) :
    below b (s+1) i = below b s i + if i ∈ candidates b s then 1 else 0 := by
  have h1 : below b s i ≤ below b (s+1) i := below_monotone b i (Nat.le_succ s)
  have h2 := below_step b s i
  by_cases h : below b s i < below b (s+1) i
  · have hi : i ∈ candidates b s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [if_pos hi]
    omega
  · have hi : i ∉ candidates b s := fun hm => h (Finset.mem_filter.mp hm).2
    rw [if_neg hi]
    omega

theorem count_succ_eq (b : I → ℝ) (s : ℕ) :
    count b (s+1) = count b s + (candidates b s).card := by
  classical
  unfold count
  simp only [below_succ_eq b s,Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  simp

/-- The monotone count has a sharp integer cut in the expressible search
range from the paper. In particular the remaining stock is less than n. -/
theorem exists_stock_cut (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (R : ℕ) :
    ∃ s : ℕ,
      s < ⌈(Finset.univ : Finset I).sup' Finset.univ_nonempty b⌉₊ + R + 1 ∧
      count b s ≤ R ∧ R < count b (s+1) := by
  classical
  let m := (Finset.univ : Finset I).sup' Finset.univ_nonempty b
  let B := ⌈m⌉₊ + R + 1
  obtain ⟨i⟩ := ‹Nonempty I›
  have hB : R < count b B := by
    have hm : b i ≤ m := Finset.le_sup' b (Finset.mem_univ i)
    have hc := Nat.le_ceil m
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := below b B)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    apply (below_iff_priority b B i R).mpr
    dsimp [B]
    push_cast
    linarith
  have hzero : count b 0 = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Nat.ceil_eq_zero.mpr
    simp [hb j]
  let ok := fun s => decide (count b s ≤ R)
  have ho : ok 0 = true := by simp [ok,hzero]
  have hh : ok B = false := by simp [ok,not_le_of_gt hB]
  have hBpos : 0 < B := by dsimp [B]; omega
  obtain ⟨_,hbound,hlo,hhi⟩ := binaryCut_correct ok 0 B ho hh hBpos
  exact ⟨(binaryCut ok 0 B).1,hbound,of_decide_eq_true hlo,lt_of_not_ge (of_decide_eq_false hhi)⟩

private theorem choose_smallest (C : Finset I) (f : I → ℝ) (r : ℕ) (hr : r ≤ C.card) :
    ∃ P ⊆ C, P.card = r ∧ ∀ i ∈ P, ∀ j ∈ C, j ∉ P → f i ≤ f j := by
  classical
  let D := C.powerset.filter (fun P => P.card = r)
  have hd : D.Nonempty := by
    obtain ⟨P,hP,hcard⟩ := Finset.exists_subset_card_eq hr
    exact ⟨P,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP,hcard⟩⟩
  let sum : Finset I → ℝ := fun P => ∑ i ∈ P, f i
  obtain ⟨P,hP,he⟩ := Finset.exists_mem_eq_inf' hd sum
  have hp := Finset.mem_filter.mp hP
  have hs : P ⊆ C := Finset.mem_powerset.mp hp.1
  refine ⟨P,hs,hp.2,?_⟩
  intro i hi j hj hn
  have hnE : j ∉ P.erase i := fun h => hn (Finset.mem_of_mem_erase h)
  have hx : insert j (P.erase i) ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj ((Finset.erase_subset _ _).trans hs)),by
      rw [Finset.card_insert_of_notMem hnE,Finset.card_erase_add_one hi,hp.2]⟩
  have hmin := Finset.inf'_le sum hx
  rw [he] at hmin
  dsimp [sum] at hmin
  rw [Finset.sum_insert hnE] at hmin
  have he := Finset.sum_erase_add P f hi
  linarith

variable (M : Market I G)

/-- A global merge prefix suffices directly: only targets with a newly
awarded coin need checking, and their last awarded priority is no greater
than any other observer's current load. -/
theorem efx_after_prefix (k x : I → ℕ) (hk : EFX M k)
    (hprefix : ∀ j t, t < x j → ∀ i,
      load M k j + (t : ℝ) ≤ load M k i + (x i : ℝ)) :
    EFX M (fun i => k i + x i) := by
  intro i j
  by_cases hj : x j = 0
  · obtain ⟨ha,hb⟩ := hk i j
    simp only [hj,add_zero]
    have hlo : load M k i ≤ load M (fun a => k a + x a) i := by
      simp only [load,Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (x i)]
    exact ⟨fun g hg => (ha g hg).trans hlo,fun h => (hb h).trans hlo⟩
  · have hlt : x j - 1 < x j := by omega
    have he : (x j : ℝ) = ((x j - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show x j = (x j - 1) + 1 by omega)
    have hp := hprefix j (x j-1) hlt i
    simp only [load,Nat.cast_add] at hp ⊢
    exact ⟨fun g _ => by linarith [heavy_le_base M i j, M.cheapest i g],fun _ => by
      linarith [heavy_le_base M i j]⟩

/-- The compressed surplus computation. Batch all priorities below s,
then choose exactly the residual number from the single next-priority slab,
in nondecreasing priority order. The formal statement verifies the count,
cut, feasible stock, EFX, and ordering condition; it is not a machine
runtime/bit-complexity claim. -/
theorem compressed_surplus (k : I → ℕ) (hk : EFX M k) (R : ℕ) :
    ∃ (s : ℕ) (P : Finset I),
      let b := load M k
      let C := candidates b s
      let x := fun i => below b s i + if i ∈ P then 1 else 0
      s < ⌈(Finset.univ : Finset I).sup' Finset.univ_nonempty b⌉₊ + R + 1 ∧
      count b s ≤ R ∧ R < count b (s+1) ∧
      P ⊆ C ∧ P.card = R - count b s ∧ P.card < Fintype.card I ∧
      (∀ i ∈ P, ∀ j ∈ C, j ∉ P →
        b i + (below b s i : ℝ) ≤ b j + (below b s j : ℝ)) ∧
      (∀ j t, t < x j → ∀ i, b j + (t : ℝ) ≤ b i + (x i : ℝ)) ∧
      EFX M (fun i => k i + x i) ∧ stock (fun i => k i + x i) = stock k + R := by
  classical
  let b := load M k
  have hb (i) : 0 ≤ b i := add_nonneg (base_nonneg M i) (Nat.cast_nonneg (k i))
  obtain ⟨s,hs,hLow,hHigh⟩ := exists_stock_cut b hb R
  let C := candidates b s
  let r := R - count b s
  have hr : r < C.card := by
    rw [count_succ_eq] at hHigh
    dsimp [C,r]
    omega
  let f := fun i => b i + (below b s i : ℝ)
  obtain ⟨P,hPC,hcard,hchoose⟩ := choose_smallest C f r hr.le
  let x := fun i => below b s i + if i ∈ P then 1 else 0
  have hsum : stock x = R := by
    have hs : (∑ i : I, if i ∈ P then (1:ℕ) else 0) = P.card := by
      rw [← Finset.sum_filter]
      simp
    simp only [stock,x,Finset.sum_add_distrib,hs,hcard]
    change count b s + (R - count b s) = R
    exact Nat.add_sub_of_le hLow
  have hpre (j t) (ht : t < x j) (i : I) : b j + (t : ℝ) ≤ b i + (x i : ℝ) := by
    have hx (a : I) : below b s a ≤ x a := by dsimp [x]; omega
    by_cases ht0 : t < below b s j
    · have h1 := (below_iff_priority b s j t).mp ht0
      have h2 := next_priority_ge b s i
      have hcast : (below b s i : ℝ) ≤ x i := by exact_mod_cast hx i
      linarith
    · have hj : j ∈ P := by
        by_contra he
        dsimp [x] at ht
        rw [if_neg he,add_zero] at ht
        exact ht0 ht
      have ht' : t = below b s j := by
        dsimp [x] at ht
        rw [if_pos hj] at ht
        omega
      have hnext : t < below b (s+1) j := by
        rw [ht']
        exact (Finset.mem_filter.mp (hPC hj)).2
      have hjHigh := (below_iff_priority b (s+1) j t).mp hnext
      by_cases hi : i ∈ P
      · have hix : x i = below b (s+1) i := by
          dsimp [x]
          rw [below_succ_eq,if_pos (hPC hi),if_pos hi]
        rw [hix]
        exact hjHigh.le.trans (next_priority_ge b (s+1) i)
      · by_cases hiC : i ∈ C
        · have hiEq : x i = below b s i := by simp [x,hi]
          rw [ht',hiEq]
          exact hchoose j hj i hiC hi
        · have hix : x i = below b (s+1) i := by
            dsimp [x]
            rw [below_succ_eq,if_neg hiC,if_neg hi]
          rw [hix]
          exact hjHigh.le.trans (next_priority_ge b (s+1) i)
  refine ⟨s,P,hs,hLow,hHigh,hPC,hcard,?_ ,hchoose,hpre,efx_after_prefix M k x hk hpre,?_⟩
  · exact hcard.trans_lt (hr.trans_le (Finset.card_le_univ _))
  · unfold stock
    rw [Finset.sum_add_distrib]
    exact congrArg (fun z => stock k + z) hsum

end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.compressed_surplus

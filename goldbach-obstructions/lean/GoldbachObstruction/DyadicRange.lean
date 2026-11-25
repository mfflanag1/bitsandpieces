import Mathlib

/-!
# Exact range of the pair count after fixing every dyadic fibre

Source: `campaigns/codex-two-source-ranges-2026-11-20/lean/LEAN_TRANSFER.md`,
section "Exact range after specifying every proper dyadic progression".

Fix `N = 2^k` with `k ≥ 3` and `H = N / 2`.  For a set `P` of odd integers in `[1, N)` and an
odd `r < H`, the fibre size is `f_r = |{r, r + H} ∩ P|`.  Over all such `P` with a prescribed
profile `f`, the attainable numbers of unordered pairs `{a, b} ⊆ P` with `a + b = N` are exactly
the integers in `[L, U]`, where, summing over one odd `r < H / 2` per complementary pair
`{r, s}`, `s = H - r`,
`L = Σ_r (f_r + f_s - 2)_+` and `U = Σ_r min (f_r, f_s)`.

The proof only uses `8 ∣ N`; the power-of-two statement is `range_iff_pow_two`.
-/

namespace GoldbachObstruction.DyadicRange

open Finset

/-- `|{r, r + N/2} ∩ P|`. -/
def fibre (N : ℕ) (P : Finset ℕ) (r : ℕ) : ℕ := (({r, r + N / 2} : Finset ℕ) ∩ P).card

/-- The number of unordered pairs `{a, b} ⊆ P` with `a ≠ b` and `a + b = N`,
encoded as ordered pairs with `a < b`. -/
def pairCount (N : ℕ) (P : Finset ℕ) : ℕ :=
  ((P ×ˢ P).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = N)).card

/-- One representative `r` of each complementary pair `{r, N/2 - r}`: the odd `r < N/4`. -/
def reps (N : ℕ) : Finset ℕ := (range (N / 4)).filter (fun r => r % 2 = 1)

/-- `L = Σ_r (f_r + f_s - 2)_+` with `s = N/2 - r` (truncated subtraction is `(·)_+`). -/
def lower (N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ r ∈ reps N, (f r + f (N / 2 - r) - 2)

/-- `U = Σ_r min (f_r, f_s)` with `s = N/2 - r`. -/
def upper (N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ r ∈ reps N, min (f r) (f (N / 2 - r))

/-- Pairs inside one complementary block `{r, r+H, s, s+H}`: `r + (s+H)` and `(r+H) + s`. -/
def cross (a₀ a₁ b₀ b₁ : Bool) : ℕ := (a₀ && b₁).toNat + (a₁ && b₀).toNat

/-- The sixteen local configurations (this is `DyadicFibres.localRange`). -/
theorem local_range (a₀ a₁ b₀ b₁ : Bool) :
    a₀.toNat + a₁.toNat + (b₀.toNat + b₁.toNat) - 2 ≤ cross a₀ a₁ b₀ b₁ ∧
    cross a₀ a₁ b₀ b₁ ≤ min (a₀.toNat + a₁.toNat) (b₀.toNat + b₁.toNat) := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> decide

theorem local_swap (a₀ a₁ b₀ b₁ : Bool) :
    min (cross a₀ a₁ b₀ b₁) (cross a₀ a₁ b₁ b₀) =
        a₀.toNat + a₁.toNat + (b₀.toNat + b₁.toNat) - 2 ∧
    max (cross a₀ a₁ b₀ b₁) (cross a₀ a₁ b₁ b₀) =
        min (a₀.toNat + a₁.toNat) (b₀.toNat + b₁.toNat) ∧
    cross a₀ a₁ b₀ b₁ ≤ cross a₀ a₁ b₁ b₀ + 1 ∧
    cross a₀ a₁ b₁ b₀ ≤ cross a₀ a₁ b₀ b₁ + 1 := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> decide

/-! ### Decomposition of the pair count into complementary blocks -/

lemma ite_and_eq (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then 1 else 0) = (decide p && decide q).toNat := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma pairCount_eq_card {N : ℕ} (P : Finset ℕ) (hP : ∀ x ∈ P, x % 2 = 1 ∧ x < N) :
    pairCount N P = (P.filter (fun a => a < N / 2 ∧ N - a ∈ P)).card := by
  unfold pairCount
  refine Finset.card_nbij' (fun q => q.1) (fun a => (a, N - a)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hq ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have := hP _ h1
    have := hP _ h2
    refine ⟨h1, by omega, ?_⟩
    rwa [show N - q.1 = q.2 by omega]
  · intro a ha
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at ha ⊢
    obtain ⟨h1, h2, h3⟩ := ha
    have := (hP a h1).2
    exact ⟨⟨h1, h3⟩, by omega, by omega⟩
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hq
    ext
    · rfl
    · simp only; omega
  · intro a _
    rfl

lemma card_eq_sum_odd {N : ℕ} (P : Finset ℕ) (hP : ∀ x ∈ P, x % 2 = 1 ∧ x < N) :
    (P.filter (fun a => a < N / 2 ∧ N - a ∈ P)).card =
      ∑ a ∈ (range (N / 2)).filter (fun a => a % 2 = 1),
        (if a ∈ P ∧ N - a ∈ P then 1 else 0) := by
  rw [← Finset.card_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, (hP a h1).1⟩, h1, h3⟩
  · rintro ⟨⟨h2, _⟩, h1, h3⟩
    exact ⟨h1, h2, h3⟩

lemma sum_odd_split {N : ℕ} (hN : N % 8 = 0) (g : ℕ → ℕ) :
    ∑ a ∈ (range (N / 2)).filter (fun a => a % 2 = 1), g a =
      ∑ r ∈ reps N, (g r + g (N / 2 - r)) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => a < N / 4), Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [reps, mem_filter, mem_range]
    omega
  · refine Finset.sum_nbij' (fun a => N / 2 - a) (fun r => N / 2 - r) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [reps, mem_filter, mem_range] at ha ⊢
      omega
    · intro r hr
      simp only [reps, mem_filter, mem_range] at hr ⊢
      omega
    · intro a ha
      simp only [mem_filter, mem_range] at ha
      omega
    · intro r hr
      simp only [reps, mem_filter, mem_range] at hr
      omega
    · intro a ha
      simp only [mem_filter, mem_range] at ha
      simp only [show N / 2 - (N / 2 - a) = a by omega]

/-- `pairCount` is the number of two-element subsets of `P` with element sum `N`. -/
theorem pairCount_eq_card_powersetCard (N : ℕ) (P : Finset ℕ) :
    pairCount N P = ((P.powersetCard 2).filter (fun e => ∑ x ∈ e, x = N)).card := by
  unfold pairCount
  apply Finset.card_bij (fun q _ => ({q.1, q.2} : Finset ℕ))
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair (ne_of_lt h3)⟩, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.sum_pair (ne_of_lt h3)]; exact h4
  · intro q1 hq1 q2 hq2 heq
    simp only [mem_filter, mem_product] at hq1 hq2
    have h1 : q1.1 ∈ ({q2.1, q2.2} : Finset ℕ) := by rw [← heq]; simp
    have h2 : q1.2 ∈ ({q2.1, q2.2} : Finset ℕ) := by rw [← heq]; simp
    have h3 : q2.1 ∈ ({q1.1, q1.2} : Finset ℕ) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    ext <;> omega
  · intro e he
    simp only [mem_filter, mem_powersetCard] at he
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.sum_pair hab] at hsum
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨(a, b), ?_, rfl⟩
      simp only [mem_filter, mem_product]
      exact ⟨⟨hsub (by simp), hsub (by simp)⟩, h, hsum⟩
    · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
      simp only [mem_filter, mem_product]
      exact ⟨⟨hsub (by simp), hsub (by simp)⟩, h, by omega⟩

/-- The pair count is the sum of the block counts. -/
theorem pairCount_eq_sum {N : ℕ} (hN : N % 8 = 0) (P : Finset ℕ)
    (hP : ∀ x ∈ P, x % 2 = 1 ∧ x < N) :
    pairCount N P = ∑ r ∈ reps N,
      cross (decide (r ∈ P)) (decide (r + N / 2 ∈ P))
        (decide (N / 2 - r ∈ P)) (decide (N - r ∈ P)) := by
  rw [pairCount_eq_card P hP, card_eq_sum_odd P hP, sum_odd_split hN]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [reps, mem_filter, mem_range] at hr
  rw [show N - (N / 2 - r) = r + N / 2 by omega, ite_and_eq, ite_and_eq, cross]
  rw [Bool.and_comm (decide (N / 2 - r ∈ P))]

theorem fibre_eq {N : ℕ} (hN : 0 < N / 2) (P : Finset ℕ) (r : ℕ) :
    fibre N P r = (decide (r ∈ P)).toNat + (decide (r + N / 2 ∈ P)).toNat := by
  unfold fibre
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter,
    Finset.sum_pair (by omega : r ≠ r + N / 2)]
  by_cases h1 : r ∈ P <;> by_cases h2 : r + N / 2 ∈ P <;> simp [h1, h2]

/-! ### The forward inclusion -/

theorem bounds_of_profile {N : ℕ} (hN : N % 8 = 0) (hN0 : 0 < N) (f : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ x ∈ P, x % 2 = 1 ∧ x < N)
    (hf : ∀ r, r % 2 = 1 → r < N / 2 → fibre N P r = f r) :
    lower N f ≤ pairCount N P ∧ pairCount N P ≤ upper N f := by
  have hH : 0 < N / 2 := by omega
  rw [pairCount_eq_sum hN P hP]
  constructor
  · apply Finset.sum_le_sum
    intro r hr
    simp only [reps, mem_filter, mem_range] at hr
    have h1 := hf r hr.2 (by omega)
    have h2 := hf (N / 2 - r) (by omega) (by omega)
    rw [fibre_eq hH] at h1 h2
    rw [show N / 2 - r + N / 2 = N - r by omega] at h2
    rw [← h1, ← h2]
    exact (local_range _ _ _ _).1
  · apply Finset.sum_le_sum
    intro r hr
    simp only [reps, mem_filter, mem_range] at hr
    have h1 := hf r hr.2 (by omega)
    have h2 := hf (N / 2 - r) (by omega) (by omega)
    rw [fibre_eq hH] at h1 h2
    rw [show N / 2 - r + N / 2 = N - r by omega] at h2
    rw [← h1, ← h2]
    exact (local_range _ _ _ _).2

/-! ### A discrete intermediate-value lemma -/

theorem exists_choice (s : Finset ℕ) (g : ℕ → Bool → ℕ)
    (hg : ∀ i ∈ s, g i true ≤ g i false + 1 ∧ g i false ≤ g i true + 1) (j : ℕ)
    (hlo : ∑ i ∈ s, min (g i false) (g i true) ≤ j)
    (hhi : j ≤ ∑ i ∈ s, max (g i false) (g i true)) :
    ∃ c : ℕ → Bool, ∑ i ∈ s, g i (c i) = j := by
  induction s using Finset.induction_on generalizing j with
  | empty => exact ⟨fun _ => false, by simp_all⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hlo hhi
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ i ∈ s, g i true ≤ g i false + 1 ∧ g i false ≤ g i true + 1 :=
      fun i hi => hg i (mem_insert_of_mem hi)
    -- choose the value `v ∈ {min, max}` at `a`
    obtain ⟨b, v, hb, hv⟩ : ∃ b v, g a b = v ∧
        ∑ i ∈ s, min (g i false) (g i true) ≤ j - v ∧
        j - v ≤ ∑ i ∈ s, max (g i false) (g i true) ∧ v ≤ j := by
      by_cases hcase : j ≤ min (g a false) (g a true) + ∑ i ∈ s, max (g i false) (g i true)
      · by_cases hab : g a false ≤ g a true
        · refine ⟨false, g a false, rfl, ?_, ?_, ?_⟩ <;>
            simp only [min_eq_left hab] at hlo hcase <;> omega
        · refine ⟨true, g a true, rfl, ?_, ?_, ?_⟩ <;>
            simp only [min_eq_right (le_of_lt (not_le.mp hab))] at hlo hcase <;> omega
      · have hsm : ∑ i ∈ s, min (g i false) (g i true) ≤ ∑ i ∈ s, max (g i false) (g i true) :=
          Finset.sum_le_sum (fun i _ => min_le_max)
        by_cases hab : g a false ≤ g a true
        · refine ⟨true, g a true, rfl, ?_, ?_, ?_⟩ <;>
            simp only [min_eq_left hab, max_eq_right hab] at hlo hhi hcase <;> omega
        · refine ⟨false, g a false, rfl, ?_, ?_, ?_⟩ <;>
            simp only [min_eq_right (le_of_lt (not_le.mp hab)),
              max_eq_left (le_of_lt (not_le.mp hab))] at hlo hhi hcase <;> omega
    obtain ⟨c, hc⟩ := ih hgs (j - v) hv.1 hv.2.1
    refine ⟨fun i => if i = a then b else c i, ?_⟩
    rw [Finset.sum_insert ha]
    beta_reduce
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_neg (by rintro rfl; exact ha hi)]), hc, hb]
    omega

/-! ### The reverse inclusion: an explicit construction -/

/-- The lift bit of `x` in the constructed set.  On the representative fibre `r` the low lift
carries `[f r ≥ 1]` and the high lift `[f r ≥ 2]`; on the complementary fibre the same holds,
with the two lifts exchanged when `c` (indexed by the representative) is `true`. -/
def bit (N : ℕ) (f : ℕ → ℕ) (c : ℕ → Bool) (x : ℕ) : Bool :=
  let t := if x < N / 2 then x else x - N / 2
  let sw := if t < N / 4 then false else c (N / 2 - t)
  if decide (N / 2 ≤ x) != sw then decide (2 ≤ f t) else decide (1 ≤ f t)

/-- The constructed set. -/
def build (N : ℕ) (f : ℕ → ℕ) (c : ℕ → Bool) : Finset ℕ :=
  (range N).filter (fun x => x % 2 = 1 ∧ bit N f c x = true)

lemma build_odd (N : ℕ) (f : ℕ → ℕ) (c : ℕ → Bool) :
    ∀ x ∈ build N f c, x % 2 = 1 ∧ x < N := by
  intro x hx
  simp only [build, mem_filter, mem_range] at hx
  exact ⟨hx.2.1, hx.1⟩

lemma decide_mem_build {N : ℕ} (f : ℕ → ℕ) (c : ℕ → Bool) {x : ℕ} (hx : x % 2 = 1)
    (hxN : x < N) : decide (x ∈ build N f c) = bit N f c x := by
  simp only [build, mem_filter, mem_range, hxN, hx, true_and]
  cases bit N f c x <;> simp

lemma toNat_one_add_two (n : ℕ) (hn : n ≤ 2) :
    (decide (1 ≤ n)).toNat + (decide (2 ≤ n)).toNat = n := by
  interval_cases n <;> decide

lemma bit_low {N : ℕ} (f : ℕ → ℕ) (c : ℕ → Bool) {x : ℕ} (h4 : x < N / 4) :
    bit N f c x = decide (1 ≤ f x) := by
  have e1 : x < N / 2 := by omega
  have e2 : ¬ N / 2 ≤ x := by omega
  simp [bit, e1, e2, h4]

lemma bit_high {N : ℕ} (f : ℕ → ℕ) (c : ℕ → Bool) {x : ℕ} (h4 : x < N / 4) :
    bit N f c (x + N / 2) = decide (2 ≤ f x) := by
  have e1 : ¬ x + N / 2 < N / 2 := by omega
  have e2 : N / 2 ≤ x + N / 2 := by omega
  have e3 : x + N / 2 - N / 2 = x := by omega
  simp [bit, e1, e2, e3, h4]

lemma bit_low' {N : ℕ} (f : ℕ → ℕ) (c : ℕ → Bool) {x : ℕ} (hx : x < N / 2)
    (h4 : ¬ x < N / 4) :
    bit N f c x = if c (N / 2 - x) then decide (2 ≤ f x) else decide (1 ≤ f x) := by
  have e2 : ¬ N / 2 ≤ x := by omega
  cases h : c (N / 2 - x) <;> simp [bit, hx, e2, h4, h]

lemma bit_high' {N : ℕ} (f : ℕ → ℕ) (c : ℕ → Bool) {x : ℕ} (h4 : ¬ x < N / 4) :
    bit N f c (x + N / 2) = if c (N / 2 - x) then decide (1 ≤ f x) else decide (2 ≤ f x) := by
  have e1 : ¬ x + N / 2 < N / 2 := by omega
  have e2 : N / 2 ≤ x + N / 2 := by omega
  have e3 : x + N / 2 - N / 2 = x := by omega
  cases h : c (N / 2 - x) <;> simp [bit, e1, e2, e3, h4, h]

lemma fibre_build {N : ℕ} (hN : N % 8 = 0) (f : ℕ → ℕ)
    (hf : ∀ r, r % 2 = 1 → r < N / 2 → f r ≤ 2) (c : ℕ → Bool) :
    ∀ r, r % 2 = 1 → r < N / 2 → fibre N (build N f c) r = f r := by
  intro r hr hrH
  rw [fibre_eq (by omega), decide_mem_build (x := r) f c hr (by omega),
    decide_mem_build (x := r + N / 2) f c (by omega) (by omega)]
  have hfr := hf r hr hrH
  by_cases h4 : r < N / 4
  · rw [bit_low f c h4, bit_high f c h4]
    exact toNat_one_add_two (f r) hfr
  · rw [bit_low' f c hrH h4, bit_high' f c h4]
    cases c (N / 2 - r)
    · simpa using toNat_one_add_two (f r) hfr
    · simpa [Nat.add_comm] using toNat_one_add_two (f r) hfr

/-- The block count of the constructed set at a representative `r`. -/
def blockVal (N : ℕ) (f : ℕ → ℕ) (r : ℕ) (b : Bool) : ℕ :=
  if b then cross (decide (1 ≤ f r)) (decide (2 ≤ f r))
      (decide (2 ≤ f (N / 2 - r))) (decide (1 ≤ f (N / 2 - r)))
  else cross (decide (1 ≤ f r)) (decide (2 ≤ f r))
      (decide (1 ≤ f (N / 2 - r))) (decide (2 ≤ f (N / 2 - r)))

lemma pairCount_build {N : ℕ} (hN : N % 8 = 0) (f : ℕ → ℕ) (c : ℕ → Bool) :
    pairCount N (build N f c) = ∑ r ∈ reps N, blockVal N f r (c r) := by
  rw [pairCount_eq_sum hN _ (build_odd N f c)]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [reps, mem_filter, mem_range] at hr
  have hs : N / 2 - r < N / 2 := by omega
  have hs4 : ¬ N / 2 - r < N / 4 := by omega
  have hsr : N / 2 - (N / 2 - r) = r := by omega
  have hNr : N - r = (N / 2 - r) + N / 2 := by omega
  rw [decide_mem_build (x := r) f c hr.2 (by omega),
    decide_mem_build (x := r + N / 2) f c (by omega) (by omega),
    decide_mem_build (x := N / 2 - r) f c (by omega) (by omega),
    decide_mem_build (x := N - r) f c (by omega) (by omega), hNr,
    bit_low f c hr.1, bit_high f c hr.1, bit_low' f c hs hs4, bit_high' f c hs4, hsr]
  cases c r <;> simp [blockVal]

lemma blockVal_props {N : ℕ} (f : ℕ → ℕ) (r : ℕ) (h1 : f r ≤ 2) (h2 : f (N / 2 - r) ≤ 2) :
    min (blockVal N f r false) (blockVal N f r true) = f r + f (N / 2 - r) - 2 ∧
    max (blockVal N f r false) (blockVal N f r true) = min (f r) (f (N / 2 - r)) ∧
    blockVal N f r true ≤ blockVal N f r false + 1 ∧
    blockVal N f r false ≤ blockVal N f r true + 1 := by
  have h := local_swap (decide (1 ≤ f r)) (decide (2 ≤ f r))
    (decide (1 ≤ f (N / 2 - r))) (decide (2 ≤ f (N / 2 - r)))
  rw [toNat_one_add_two _ h1, toNat_one_add_two _ h2] at h
  simp only [blockVal, Bool.false_eq_true, if_false, if_true]
  omega

theorem exists_of_bounds {N : ℕ} (hN : N % 8 = 0) (hN0 : 0 < N) (f : ℕ → ℕ)
    (hf : ∀ r, r % 2 = 1 → r < N / 2 → f r ≤ 2) (j : ℕ)
    (hlo : lower N f ≤ j) (hhi : j ≤ upper N f) :
    ∃ P : Finset ℕ, (∀ x ∈ P, x % 2 = 1 ∧ x < N) ∧
      (∀ r, r % 2 = 1 → r < N / 2 → fibre N P r = f r) ∧ pairCount N P = j := by
  have hprops : ∀ r ∈ reps N,
      min (blockVal N f r false) (blockVal N f r true) = f r + f (N / 2 - r) - 2 ∧
      max (blockVal N f r false) (blockVal N f r true) = min (f r) (f (N / 2 - r)) ∧
      blockVal N f r true ≤ blockVal N f r false + 1 ∧
      blockVal N f r false ≤ blockVal N f r true + 1 := by
    intro r hr
    simp only [reps, mem_filter, mem_range] at hr
    exact blockVal_props f r (hf r hr.2 (by omega)) (hf _ (by omega) (by omega))
  obtain ⟨c, hc⟩ := exists_choice (reps N) (blockVal N f) (fun i hi => (hprops i hi).2.2) j
    (by rw [Finset.sum_congr rfl (fun i hi => (hprops i hi).1)]; exact hlo)
    (by rw [Finset.sum_congr rfl (fun i hi => (hprops i hi).2.1)]; exact hhi)
  exact ⟨build N f c, build_odd N f c, fibre_build hN f hf c,
    by rw [pairCount_build hN f c, hc]⟩

/-! ### Main theorems -/

/-- **Exact range theorem, `8 ∣ N` form.** -/
theorem range_iff {N : ℕ} (hN : N % 8 = 0) (hN0 : 0 < N) (f : ℕ → ℕ)
    (hf : ∀ r, r % 2 = 1 → r < N / 2 → f r ≤ 2) (j : ℕ) :
    (∃ P : Finset ℕ, (∀ x ∈ P, x % 2 = 1 ∧ x < N) ∧
      (∀ r, r % 2 = 1 → r < N / 2 → fibre N P r = f r) ∧ pairCount N P = j) ↔
    lower N f ≤ j ∧ j ≤ upper N f := by
  constructor
  · rintro ⟨P, hP, hfP, rfl⟩
    exact bounds_of_profile hN hN0 f P hP hfP
  · rintro ⟨h1, h2⟩
    exact exists_of_bounds hN hN0 f hf j h1 h2

/-- **Exact dyadic fibre-range theorem.** Let `N = 2^k`, `k ≥ 3`, and let `f` assign to each odd
`r < N/2` a value in `{0, 1, 2}`.  Then an integer `j` is the number of unordered pairs
`{a, b} ⊆ P` with `a + b = N`, for some set `P` of odd integers in `[1, N)` with
`|{r, r + N/2} ∩ P| = f r` for every odd `r < N/2`, if and only if `L ≤ j ≤ U`. -/
theorem range_iff_pow_two (k : ℕ) (hk : 3 ≤ k) (f : ℕ → ℕ)
    (hf : ∀ r, r % 2 = 1 → r < 2 ^ k / 2 → f r ≤ 2) (j : ℕ) :
    (∃ P : Finset ℕ, (∀ x ∈ P, x % 2 = 1 ∧ x < 2 ^ k) ∧
      (∀ r, r % 2 = 1 → r < 2 ^ k / 2 → fibre (2 ^ k) P r = f r) ∧
      pairCount (2 ^ k) P = j) ↔
    lower (2 ^ k) f ≤ j ∧ j ≤ upper (2 ^ k) f := by
  have h8 : 2 ^ k % 8 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [pow_add]; simp
  exact range_iff h8 (by positivity) f hf j

/-- The width `U - L` equals the number of ambiguous blocks, those with `f r = f s = 1`. -/
theorem upper_sub_lower {N : ℕ} (f : ℕ → ℕ)
    (hf : ∀ r ∈ reps N, f r ≤ 2 ∧ f (N / 2 - r) ≤ 2) :
    upper N f = lower N f + ((reps N).filter (fun r => f r = 1 ∧ f (N / 2 - r) = 1)).card := by
  rw [Finset.card_filter, upper, lower, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨h1, h2⟩ := hf r hr
  split_ifs with h <;> omega


end GoldbachObstruction.DyadicRange

import Mathlib.Tactic

open scoped BigOperators
namespace BitsAndPieces.EFXReserve
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- Each physical noncoin copy has a type-independent token in G. This
also permits arbitrarily many types and any fixed split of winner ties.
Coin values have already been divided out, so every coin is worth one. -/
structure Market (I G : Type*) where
  value : I → G → ℝ
  owner : G → I
  cheapest : ∀ i g, 1 ≤ value i g
  wins : ∀ i g, value i g ≤ value (owner g) g

variable (M : Market I G)

def bundle (j : I) : Finset G := Finset.univ.filter (fun g => M.owner g = j)

def heavy (i j : I) : ℝ := ∑ g ∈ bundle M j, M.value i g

def base (i : I) : ℝ := heavy M i i

def load (k : I → ℕ) (i : I) : ℝ := base M i + k i

/-- Literal EFX: after deleting any noncoin item present, or after deleting
one coin when present, the observer weakly prefers her own unchanged bundle. -/
def EFX (k : I → ℕ) : Prop :=
  ∀ i j, (∀ g, M.owner g = j →
    heavy M i j + (k j : ℝ) - M.value i g ≤ load M k i) ∧
    (0 < k j → heavy M i j + (k j : ℝ) - 1 ≤ load M k i)

def stock (k : I → ℕ) : ℕ := ∑ i, k i

theorem heavy_le_base (i j : I) : heavy M i j ≤ base M j := by
  apply Finset.sum_le_sum
  intro g hg
  have he := (Finset.mem_filter.mp hg).2
  simpa only [he] using M.wins i g

theorem base_nonneg (i : I) : 0 ≤ base M i := by
  exact Finset.sum_nonneg (fun g _ => (by norm_num : (0 : ℝ) ≤ 1).trans (M.cheapest i g))

/-- Componentwise minimum, unlike componentwise enlargement, preserves EFX. -/
theorem efx_min {k p : I → ℕ} (hk : EFX M k) (hp : EFX M p) :
    EFX M (fun i => min (k i) (p i)) := by
  let f := fun i => min (k i) (p i)
  have hm (x : I → ℕ) (hx : EFX M x) (i j : I)
      (hi : f i = x i) (hj : f j ≤ x j) :
      (∀ g, M.owner g = j → heavy M i j + (f j : ℝ) - M.value i g ≤ load M f i) ∧
      (0 < f j → heavy M i j + (f j : ℝ) - 1 ≤ load M f i) := by
    have hCast : (f j : ℝ) ≤ x j := by exact_mod_cast hj
    have hiLoad : load M f i = load M x i := by simp [load,hi]
    obtain ⟨hGoods,hCoin⟩ := hx i j
    exact ⟨fun g hg => (by linarith : heavy M i j + (f j : ℝ) - M.value i g ≤
      heavy M i j + (x j : ℝ) - M.value i g).trans ((hGoods g hg).trans_eq hiLoad.symm),
      fun hj0 => (by linarith : heavy M i j + (f j : ℝ) - 1 ≤
        heavy M i j + (x j : ℝ) - 1).trans ((hCoin (hj0.trans_le hj)).trans_eq hiLoad.symm)⟩
  intro i j
  by_cases h : k i ≤ p i
  · exact hm k hk i j (min_eq_left h) (min_le_left _ _)
  · exact hm p hp i j (min_eq_right (le_of_not_ge h)) (min_le_right _ _)

/-- Standard interval price leveling is an actual witness of EFX. -/
theorem efx_of_bounded_spread (k : I → ℕ) (H : ℝ)
    (hl : ∀ i, H - 1 ≤ load M k i) (hu : ∀ i, load M k i ≤ H) : EFX M k := by
  intro i j
  have h := heavy_le_base M i j
  have hj := hu j
  change base M j + (k j : ℝ) ≤ H at hj
  exact ⟨fun g _ => by linarith [hl i, M.cheapest i g],
    fun _ => by linarith [hl i]⟩

/-- Explicit integer ceiling seed of width one. -/
theorem efx_exists [Nonempty I] : ∃ k : I → ℕ, EFX M k := by
  classical
  let H := (Finset.univ : Finset I).sup' Finset.univ_nonempty (base M)
  have hu (i) : base M i ≤ H := Finset.le_sup' (base M) (Finset.mem_univ i)
  let k := fun i => ⌈H - 1 - base M i⌉₊
  apply Exists.intro k
  apply efx_of_bounded_spread M k H
  · intro i
    have hl : H - 1 - base M i ≤ (k i : ℝ) := Nat.le_ceil _
    dsimp [load]
    linarith
  · intro i
    change base M i + (⌈H - 1 - base M i⌉₊ : ℝ) ≤ H
    by_cases hi : H - 1 - base M i ≤ 0
    · simp only [Nat.ceil_eq_zero.mpr hi, Nat.cast_zero, add_zero]
      exact hu i
    · have ht := Nat.ceil_lt_add_one (lt_of_not_ge hi).le
      linarith

/-- Minimize total stock first. Closure under pairwise minimum promotes any
minimum-stock EFX vector to the unique componentwise least vector. -/
theorem least_efx [Nonempty I] :
    ∃ k : I → ℕ, EFX M k ∧ ∀ p, EFX M p → ∀ i, k i ≤ p i := by
  classical
  have h : ∃ n : ℕ, ∃ k : I → ℕ, EFX M k ∧ stock k = n := by
    obtain ⟨x,hx⟩ := efx_exists M
    exact ⟨stock x,x,hx,rfl⟩
  obtain ⟨k,hk,hn⟩ := Nat.find_spec h
  refine ⟨k,hk, fun p hp i => ?_⟩
  by_contra! hi
  let m := fun j => min (k j) (p j)
  have hlt : stock m < stock k := by
    unfold stock
    apply Finset.sum_lt_sum (fun j _ => min_le_left _ _)
    exact ⟨i,Finset.mem_univ _,by simpa [m,min_eq_right hi.le] using hi⟩
  exact (not_lt_of_ge (Nat.find_min' h ⟨m,efx_min M hk hp,rfl⟩)) (hn ▸ hlt)

noncomputable def addCoin (k : I → ℕ) (j : I) (i : I) : ℕ := if i = j then k i + 1 else k i

theorem stock_add_coin (k : I → ℕ) (j : I) : stock (addCoin k j) = stock k + 1 := by
  classical
  have h : addCoin k j = fun i => k i + if i = j then 1 else 0 := by
    funext i
    by_cases hi : i = j <;> simp [addCoin,hi]
  rw [stock,h,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  rfl

/-- Direct mathematical justification of the surplus step, not merely a
stock count: the recipient's old bundle is not envied by any observer. -/
theorem efx_add_minimum {k : I → ℕ} (hk : EFX M k) (j : I)
    (hj : ∀ i, load M k j ≤ load M k i) : EFX M (addCoin k j) := by
  let p := addCoin k j
  have hp (i) : k i ≤ p i := by by_cases hi : i=j <;> simp [p,addCoin,hi]
  have hlo (i) : load M k i ≤ load M p i := by
    have hcast : (k i : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp i
    dsimp [load]
    linarith
  change EFX M p
  intro i s
  by_cases h : s = j
  · subst s
    have he : (p j : ℝ) = (k j : ℝ) + 1 := by simp [p,addCoin]
    have hPrev : heavy M i j + (k j : ℝ) ≤ load M p i := by
      have hload := (hj i).trans (hlo i)
      dsimp [load] at hload ⊢
      linarith [heavy_le_base M i j]
    exact ⟨fun g _ => by rw [he]; linarith [M.cheapest i g],fun _ => by rw [he]; linarith⟩
  · have he : p s = k s := if_neg h
    obtain ⟨ha,hb⟩ := hk i s
    exact ⟨fun g hg => by rw [he]; exact (ha g hg).trans (hlo i),
      fun hs => by rw [he] at hs ⊢; exact (hb hs).trans (hlo i)⟩

theorem efx_at_larger_stock [Nonempty I] (k : I → ℕ) (hk : EFX M k) (r : ℕ) :
    ∃ p, EFX M p ∧ stock p = stock k + r := by
  classical
  induction r with
  | zero => exact ⟨k,hk,by simp⟩
  | succ r ih =>
    obtain ⟨p,hp,hs⟩ := ih
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) (load M p)
    have hmin (i : I) := (hj.symm ▸ Finset.inf'_le (load M p) (Finset.mem_univ i) :
      load M p j ≤ load M p i)
    refine ⟨addCoin p j,efx_add_minimum M hp j hmin,?_⟩
    rw [stock_add_coin,hs]
    omega

/-- Exact EFX-stock threshold for the fixed highest normalized bid
allocation. No assertion about other tie splits is needed or made. -/
theorem exact_stock_threshold [Nonempty I] :
    ∃ k : I → ℕ, EFX M k ∧ (∀ p, EFX M p → ∀ i, k i ≤ p i) ∧
      ∀ K : ℕ, (∃ p, EFX M p ∧ stock p = K) ↔ stock k ≤ K := by
  classical
  obtain ⟨k,hk,hleast⟩ := least_efx M
  refine ⟨k,hk,hleast,fun K => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,rfl⟩
    exact Finset.sum_le_sum (fun i _ => hleast p hp i)
  · intro h
    obtain ⟨p,hp,hs⟩ := efx_at_larger_stock M k hk (K-stock k)
    exact ⟨p,hp,hs.trans (Nat.add_sub_of_le h)⟩

end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.exact_stock_threshold

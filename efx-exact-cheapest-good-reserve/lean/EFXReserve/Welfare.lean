import EFXReserve.Threshold

open scoped BigOperators
namespace BitsAndPieces.EFXReserve
open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- A competing fractional allocation of the same supplies. Noncoin copies
can be split separately; coin amounts are aggregated since coins are identical.
Allowing some items to go unassigned only strengthens the theorem. -/
structure Fractional (I G : Type*) [Fintype I] (K : ℕ) where
  goods : I → G → ℝ
  coins : I → ℝ
  goods_nonneg : ∀ i g, 0 ≤ goods i g
  coins_nonneg : ∀ i, 0 ≤ coins i
  goods_supply : ∀ g, (∑ i, goods i g) ≤ 1
  coin_supply : (∑ i, coins i) ≤ K

variable (M : Market I G)

def utility {K : ℕ} (p : Fractional I G K) (i : I) : ℝ :=
  (∑ g, p.goods i g * M.value i g) + p.coins i

def FractionallyPO (k : I → ℕ) : Prop :=
  ¬ ∃ p : Fractional I G (stock k), (∀ i, load M k i ≤ utility M p i) ∧
    ∃ i, load M k i < utility M p i

theorem sum_base :
    (∑ i, base M i) = ∑ g, M.value (M.owner g) g := by
  classical
  simp only [base,heavy,bundle,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (M.owner g)]
  · simp
  · intro i _ hne
    simp [Ne.symm hne]
  · simp

/-- The total normalized utility is a positive-weight welfare certificate,
so fractional Pareto optimality holds for every coin award vector,
including when that vector is not EFX. -/
theorem welfare_upper (k : I → ℕ) (p : Fractional I G (stock k)) :
    (∑ i, utility M p i) ≤ ∑ i, load M k i := by
  simp only [utility,Finset.sum_add_distrib,load]
  rw [sum_base, ← Nat.cast_sum]
  apply add_le_add _ p.coin_supply
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro g _
  calc
    _ ≤ ∑ i, p.goods i g * M.value (M.owner g) g :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (M.wins i g) (p.goods_nonneg i g))
    _ = (∑ i, p.goods i g) * M.value (M.owner g) g := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (p.goods_supply g)
        ((by norm_num : (0 : ℝ) ≤ 1).trans (M.cheapest _ _))

theorem fractionally_pareto_optimal (k : I → ℕ) : FractionallyPO M k := by
  classical
  rintro ⟨p,hweak,i,hstrict⟩
  have he := Finset.sum_lt_sum (s := (Finset.univ : Finset I)) (fun i _ => hweak i)
    ⟨i,Finset.mem_univ _,hstrict⟩
  exact (not_lt_of_ge (welfare_upper M k p)) he

/-- Unnormalized formulation: coins have agent-specific strictly positive
values, but are weakly cheapest in every row. Noncoin ownership only
maximizes the stipulated normalized values, with arbitrary winner ties. -/
structure RawMarket (I G : Type*) where
  value : I → G → ℝ
  coin : I → ℝ
  owner : G → I
  coin_pos : ∀ i, 0 < coin i
  cheapest : ∀ i g, coin i ≤ value i g
  wins : ∀ i g, value i g / coin i ≤ value (owner g) g / coin (owner g)

def RawMarket.normalize (A : RawMarket I G) : Market I G where
  value i g := A.value i g / A.coin i
  owner := A.owner
  cheapest i g := (le_div_iff₀ (A.coin_pos i)).mpr (by simpa using A.cheapest i g)
  wins := A.wins

variable (A : RawMarket I G)

def rawHeavy (i j : I) : ℝ := ∑ g ∈ bundle A.normalize j, A.value i g

def rawLoad (k : I → ℕ) (i : I) : ℝ := rawHeavy A i i + A.coin i * (k i : ℝ)

def RawEFX (k : I → ℕ) : Prop :=
  ∀ i j, (∀ g, A.owner g = j →
    rawHeavy A i j + A.coin i * (k j : ℝ) - A.value i g ≤ rawLoad A k i) ∧
    (0 < k j → rawHeavy A i j + A.coin i * (k j : ℝ) - A.coin i ≤ rawLoad A k i)

private theorem heavy_normalization (i j : I) :
    heavy A.normalize i j = rawHeavy A i j / A.coin i := by
  unfold heavy rawHeavy
  rw [Finset.sum_div]
  rfl

theorem raw_efx_iff (k : I → ℕ) : RawEFX A k ↔ EFX A.normalize k := by
  have he (i j : I) (r : ℝ) :
      rawHeavy A i j + A.coin i * (k j : ℝ) - r ≤ rawLoad A k i ↔
      heavy A.normalize i j + (k j : ℝ) - r / A.coin i ≤ load A.normalize k i := by
    rw [← div_le_div_iff_of_pos_right (A.coin_pos i)]
    simp only [rawLoad,add_div,sub_div,load,base,heavy_normalization]
    have hs (n : ℕ) : A.coin i * (n : ℝ) / A.coin i = n := by
      field_simp [(A.coin_pos i).ne']
    rw [hs,hs]
  have hc (i j : I) :
      rawHeavy A i j + A.coin i * (k j : ℝ) - A.coin i ≤ rawLoad A k i ↔
      heavy A.normalize i j + (k j : ℝ) - 1 ≤ load A.normalize k i := by
    simpa [(A.coin_pos i).ne'] using he i j (A.coin i)
  constructor <;> intro h i j
  · exact ⟨fun g hg => (he i j (A.value i g)).mp ((h i j).1 g hg),
      fun hi => (hc i j).mp ((h i j).2 hi)⟩
  · exact ⟨fun g hg => (he i j (A.value i g)).mpr ((h i j).1 g hg),
      fun hi => (hc i j).mpr ((h i j).2 hi)⟩

def rawUtility {K : ℕ} (p : Fractional I G K) (i : I) : ℝ :=
  (∑ g, p.goods i g * A.value i g) + A.coin i * p.coins i

def RawFractionallyPO (k : I → ℕ) : Prop :=
  ¬ ∃ p : Fractional I G (stock k), (∀ i, rawLoad A k i ≤ rawUtility A p i) ∧
    ∃ i, rawLoad A k i < rawUtility A p i

private theorem normalize_load (k : I → ℕ) (i : I) :
    load A.normalize k i = rawLoad A k i / A.coin i := by
  simp only [load,base,heavy_normalization,rawLoad,add_div]
  have he : A.coin i * (k i : ℝ) / A.coin i = k i := by field_simp [(A.coin_pos i).ne']
  rw [he]

private theorem normalize_utility {K : ℕ} (p : Fractional I G K) (i : I) :
    utility A.normalize p i = rawUtility A p i / A.coin i := by
  simp only [utility,rawUtility,add_div,Finset.sum_div]
  have he : A.coin i * p.coins i / A.coin i = p.coins i := by field_simp [(A.coin_pos i).ne']
  rw [he]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => (mul_div_assoc _ _ _).symm)

theorem raw_fractionally_pareto_optimal (k : I → ℕ) : RawFractionallyPO A k := by
  rintro ⟨p,hp,i,hi⟩
  apply fractionally_pareto_optimal A.normalize k
  refine ⟨p,fun j => ?_,i,?_⟩
  · rw [normalize_load,normalize_utility]
    exact div_le_div_of_nonneg_right (hp j) (A.coin_pos j).le
  · rw [normalize_load,normalize_utility]
    exact div_lt_div_of_pos_right hi (A.coin_pos i)

theorem unique_raw_least [Nonempty I] :
    ∃! k : I → ℕ, RawEFX A k ∧ ∀ p, RawEFX A p → ∀ i, k i ≤ p i := by
  obtain ⟨k,hk,hleast⟩ := least_efx A.normalize
  let h := (raw_efx_iff A k).mpr hk
  have hl (p) (hp : RawEFX A p) := hleast p ((raw_efx_iff A p).mp hp)
  refine ⟨k,⟨h,hl⟩,?_⟩
  intro p hp
  funext i
  exact le_antisymm (hp.2 k h i) (hl p hp.1 i)

/-- Fixed-assignment exact reserve, in original (non-normalized) utilities.
Every completion, whether EFX or not, is fractionally Pareto optimal. -/
theorem exact_raw_reserve [Nonempty I] :
    ∃ k : I → ℕ, RawEFX A k ∧ (∀ p, RawEFX A p → ∀ i, k i ≤ p i) ∧
      (∀ K : ℕ, (∃ p, RawEFX A p ∧ stock p = K) ↔ stock k ≤ K) ∧
      ∀ p, RawFractionallyPO A p := by
  obtain ⟨k,hk,hl,hs⟩ := exact_stock_threshold A.normalize
  refine ⟨k,(raw_efx_iff A k).mpr hk,fun p hp => hl p ((raw_efx_iff A p).mp hp),
    fun K => ?_,raw_fractionally_pareto_optimal A⟩
  simpa only [raw_efx_iff] using hs K

end
end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.exact_raw_reserve
#print axioms BitsAndPieces.EFXReserve.unique_raw_least

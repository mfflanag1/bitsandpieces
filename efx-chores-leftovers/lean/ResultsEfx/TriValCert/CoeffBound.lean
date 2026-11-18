/-
The comparison-line coefficient bound.

On a common tri-valued ladder the EFX comparison from agent `i` to agent `j`,
after removing one chore `g` from `i`'s own bundle, is the sign of

    a * alpha + b * beta + c * gamma,

where `(a,b,c)` are the level-count differences between `A i \ {g}` and `A j`.
This file bounds `|a|+|b|+|c|`: the naive bound is `m-1`, and for three agents
with strictly positive costs the nonempty-bundle lemma sharpens it to `m-2`.
-/
import ResultsEfx.TriValCert.Nonempty

namespace TriValCert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- How many chores of `S` agent `i` values at ladder level `k`. -/
def levelCount (lvl : ι → Fin 3) (S : Finset ι) (k : Fin 3) : ℕ :=
  (S.filter fun x => lvl x = k).card

lemma sum_levelCount (lvl : ι → Fin 3) (S : Finset ι) :
    ∑ k, levelCount lvl S k = S.card :=
  (Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (lvl x)).symm

/-- The comparison coefficient vector of the pair of bundles `(S, T)`. -/
def coeff (lvl : ι → Fin 3) (S T : Finset ι) (k : Fin 3) : ℤ :=
  (levelCount lvl S k : ℤ) - (levelCount lvl T k : ℤ)

/-- The `l1` norm of a coefficient vector is at most the total number of chores
involved in the comparison. -/
theorem coeff_l1_le_card_add_card (lvl : ι → Fin 3) (S T : Finset ι) :
    ∑ k, |coeff lvl S T k| ≤ (S.card : ℤ) + (T.card : ℤ) := by
  have hstep : ∀ k ∈ (Finset.univ : Finset (Fin 3)), |coeff lvl S T k|
      ≤ (levelCount lvl S k : ℤ) + (levelCount lvl T k : ℤ) := by
    intro k _
    calc |coeff lvl S T k| ≤ |(levelCount lvl S k : ℤ)| + |(levelCount lvl T k : ℤ)| :=
          abs_sub _ _
      _ = (levelCount lvl S k : ℤ) + (levelCount lvl T k : ℤ) := by
          rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
  calc ∑ k, |coeff lvl S T k|
      ≤ ∑ k, ((levelCount lvl S k : ℤ) + (levelCount lvl T k : ℤ)) :=
        Finset.sum_le_sum hstep
    _ = ((∑ k, levelCount lvl S k : ℕ) : ℤ) + ((∑ k, levelCount lvl T k : ℕ) : ℤ) := by
        push_cast [Finset.sum_add_distrib]
        ring
    _ = (S.card : ℤ) + (T.card : ℤ) := by rw [sum_levelCount, sum_levelCount]

/--
**The naive coefficient bound.**  For any number of agents, an EFX comparison
line from `i` to `j` has coefficient `l1` norm at most `m - 1`: the two bundles
are disjoint, and one chore has already been removed from the envier's bundle.
-/
theorem coeff_l1_le_card_sub_one (A : ι → Fin n) (lvl : ι → Fin 3) {i j : Fin n}
    (hij : i ≠ j) {g : ι} (hg : g ∈ bundle A i) :
    ∑ k, |coeff lvl ((bundle A i).erase g) (bundle A j) k| ≤ (Fintype.card ι : ℤ) - 1 := by
  have hcards := card_bundle_add_card_bundle_le (A := A) hij
  have hone : 1 ≤ (bundle A i).card := Finset.card_pos.2 ⟨g, hg⟩
  have herase : ((bundle A i).erase g).card = (bundle A i).card - 1 :=
    Finset.card_erase_of_mem hg
  have hle := coeff_l1_le_card_add_card lvl ((bundle A i).erase g) (bundle A j)
  rw [herase] at hle
  refine hle.trans ?_
  have : ((bundle A i).card - 1 : ℕ) + (bundle A j).card + 1 ≤ Fintype.card ι := by omega
  omega

/--
**The sharpened bound for three agents.**  With strictly positive costs and at
least three chores, Lemma 1 forces the third bundle to be nonempty, so the two
bundles in a comparison miss at least one chore and the coefficient `l1` norm
drops to `m - 2`.
-/
theorem coeff_l1_le_card_sub_two {c : Fin 3 → ι → ℝ} (hc : ∀ i x, 0 < c i x)
    {A : ι → Fin 3} (hA : IsEFX c A) (hm : 3 ≤ Fintype.card ι) (lvl : ι → Fin 3)
    {i j : Fin 3} (hij : i ≠ j) {g : ι} (hg : g ∈ bundle A i) :
    ∑ k, |coeff lvl ((bundle A i).erase g) (bundle A j) k| ≤ (Fintype.card ι : ℤ) - 2 := by
  have hcards := card_two_bundles_le_card_sub_one hc hA hm hij
  have hone : 1 ≤ (bundle A i).card := Finset.card_pos.2 ⟨g, hg⟩
  have herase : ((bundle A i).erase g).card = (bundle A i).card - 1 :=
    Finset.card_erase_of_mem hg
  have hle := coeff_l1_le_card_add_card lvl ((bundle A i).erase g) (bundle A j)
  rw [herase] at hle
  refine hle.trans ?_
  omega

/--
At eleven chores the sharpened bound is `9`, which is the `l1` bound the exact
ratio arrangement of `TRIVAL_M7_M11_THEOREM.md` is built from.
-/
theorem coeff_l1_le_nine_of_card_eq_eleven {c : Fin 3 → ι → ℝ} (hc : ∀ i x, 0 < c i x)
    {A : ι → Fin 3} (hA : IsEFX c A) (hm : Fintype.card ι = 11) (lvl : ι → Fin 3)
    {i j : Fin 3} (hij : i ≠ j) {g : ι} (hg : g ∈ bundle A i) :
    ∑ k, |coeff lvl ((bundle A i).erase g) (bundle A j) k| ≤ 9 := by
  have := coeff_l1_le_card_sub_two hc hA (by omega) lvl hij hg
  rw [hm] at this
  exact_mod_cast this

end TriValCert

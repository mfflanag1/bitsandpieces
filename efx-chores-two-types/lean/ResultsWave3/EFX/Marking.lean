import Mathlib
import ResultsWave3.EFX.Frame

/-!
# Lemma 5 (Marking)

Proof of the paper's Lemma 5. Seed `T = h + y` distinct piles with one chore of `A`-cost `r`
(it later becomes `H` or `Y`; both cost `r` to group `A`). Then add the unit-cost `X` chores one
at a time, each to a pile of least `A`-cost. A pile is described by whether it is seeded and by
its number `xs i` of `X` chores. `Reach` is the set of reachable count vectors; ties are broken
arbitrarily.

`Reach.inv` gives three invariants for `r ≥ 2`:
1. `A`-EFX of the piles (the scheduling argument);
2. the numbers of `X` on seeded piles differ by at most one;
3. a seeded pile holding `k ≥ 1` copies of `X` is beaten by every unseeded pile, which holds at
   least `k + 1` copies (the paper's "`r + k - 1 ≥ k + 1`" step).

`marking`: give the `b` shortest seeded piles to `B` and the others to `A`, and mark `y` seeds
on piles of size at least `K` as `Y`, where `K` is the largest size given to `B`. Every other seed
becomes `H`. The resulting allocation is EFX for both groups.

Hypotheses: `1 ≤ b ≤ T` and `y ≤ T - (b - 1)`. The paper gets these from `h ≥ b`. The paper's
`h + x + y > 2n` is used only for the side remark that unseeded piles are nonempty when
`k = 0`. The EFX conclusion does not need it, so `marking` does not assume it.
-/

namespace EFXMarking

open G3Mixed G3Mixed.Item EFXFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A`-cost of pile `i`: `r` for the seed (if any) plus one per `X`. -/
def loadA (r : ℝ) (seeded : ι → Prop) [DecidablePred seeded] (xs : ι → ℕ) (i : ι) : ℝ :=
  (if seeded i then r else 0) + xs i

/-- Count vectors reachable by adding `X` chores to least-loaded piles. -/
inductive Reach (r : ℝ) (seeded : ι → Prop) [DecidablePred seeded] : (ι → ℕ) → Prop
  | init : Reach r seeded (fun _ => 0)
  | step {xs : ι → ℕ} (p : ι) : Reach r seeded xs →
      (∀ k, loadA r seeded xs p ≤ loadA r seeded xs k) →
      Reach r seeded (Function.update xs p (xs p + 1))

variable {r : ℝ} {seeded : ι → Prop} [DecidablePred seeded]

omit [Fintype ι] in
theorem Reach.inv (hr : 2 ≤ r) {xs : ι → ℕ} (h : Reach r seeded xs) :
    (∀ i k, 1 ≤ xs i → loadA r seeded xs i - 1 ≤ loadA r seeded xs k) ∧
    (∀ i k, seeded i → seeded k → xs i ≤ xs k + 1) ∧
    (∀ i k, seeded i → ¬ seeded k → 1 ≤ xs i → xs i + 1 ≤ xs k) := by
  induction h with
  | init => exact ⟨fun i k h => by simp at h, fun i k _ _ => by simp,
      fun i k _ _ h => by simp at h⟩
  | @step xs p _ hmin ih =>
    obtain ⟨I1, I2, I3⟩ := ih
    set xs' := Function.update xs p (xs p + 1)
    have hp : xs' p = xs p + 1 := by simp [xs']
    have hne : ∀ j, j ≠ p → xs' j = xs j := fun j hj => by simp [xs', hj]
    have grow : ∀ j, loadA r seeded xs j ≤ loadA r seeded xs' j := by
      intro j
      by_cases hj : j = p
      · subst hj; simp only [loadA, hp]; push_cast; linarith
      · simp only [loadA, hne j hj]; exact le_rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i k hi
      by_cases hip : i = p
      · subst hip
        have : loadA r seeded xs' i - 1 = loadA r seeded xs i := by
          simp only [loadA, hp]; push_cast; ring
        rw [this]; exact (hmin k).trans (grow k)
      · rw [hne i hip] at hi
        have : loadA r seeded xs' i = loadA r seeded xs i := by simp only [loadA, hne i hip]
        rw [this]; exact (I1 i k hi).trans (grow k)
    · intro i k hsi hsk
      by_cases hip : i = p
      · subst hip
        by_cases hkp : k = i
        · subst hkp; omega
        · rw [hp, hne k hkp]
          have := hmin k
          simp only [loadA, hsi, hsk, if_true] at this
          have : xs i ≤ xs k := by exact_mod_cast (by linarith : (xs i : ℝ) ≤ xs k)
          omega
      · rw [hne i hip]
        by_cases hkp : k = p
        · subst hkp; rw [hp]; have := I2 i k hsi hsk; omega
        · rw [hne k hkp]; exact I2 i k hsi hsk
    · intro i k hsi hsk hi
      have hkp' : k ≠ i := fun h => hsk (h ▸ hsi)
      by_cases hip : i = p
      · subst hip
        rw [hp, hne k hkp']
        have := hmin k
        simp only [loadA, hsi, hsk, if_true, if_false, zero_add] at this
        have : xs i + 2 ≤ xs k := by exact_mod_cast (by linarith : (xs i : ℝ) + 2 ≤ xs k)
        omega
      · rw [hne i hip] at hi ⊢
        have := I3 i k hsi hsk hi
        by_cases hkp : k = p
        · subst hkp; rw [hp]; omega
        · rw [hne k hkp]; exact this

omit [Fintype ι] [DecidableEq ι] in
/-- Choosing the `b` shortest elements of a finite set. -/
theorem exists_shortest (S : Finset ι) (f : ι → ℕ) (b : ℕ) (hb : b ≤ S.card) :
    ∃ B ⊆ S, B.card = b ∧ ∀ i ∈ B, ∀ k ∈ S, k ∉ B → f i ≤ f k := by
  classical
  induction b with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨B, hBS, hBc, hB⟩ := ih (by omega)
    have hne : (S \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hBS]; omega
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (S \ B) f hne
    rw [Finset.mem_sdiff] at hk0
    refine ⟨insert k0 B, Finset.insert_subset hk0.1 hBS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hk0.2, hBc]
    · intro i hi k hk hkB
      rw [Finset.mem_insert] at hi hkB
      push Not at hkB
      rcases hi with rfl | hi
      · exact hmin k (Finset.mem_sdiff.mpr ⟨hk, hkB.2⟩)
      · exact hB i hi k hk hkB.2

/-- The pile of `i`: its seed, marked `Y` or else `H`, then `xs i` copies of `X`. -/
def pile (seeded : ι → Prop) [DecidablePred seeded] (mark : Finset ι) (xs : ι → ℕ) (i : ι) :
    List Item :=
  (if seeded i then [if i ∈ mark then Y else H] else []) ++ List.replicate (xs i) X

theorem bcost_replicate (r : ℝ) (nat e : Item) (k : ℕ) :
    bcost r nat (List.replicate k e) = k * icost r nat e := by
  simp [bcost, List.map_replicate, List.sum_replicate]

omit [Fintype ι] in
theorem bcost_pile (mark : Finset ι) (xs : ι → ℕ) (nat : Item) (i : ι) :
    bcost r nat (pile seeded mark xs i) =
      (if seeded i then icost r nat (if i ∈ mark then Y else H) else 0) +
        xs i * icost r nat X := by
  unfold pile
  rw [bcost_append, bcost_replicate]
  split_ifs <;> simp [bcost]

omit [Fintype ι] in
/-- To group `A` every pile costs its `A`-load, whatever the marking. -/
theorem bcostA_pile (mark : Finset ι) (xs : ι → ℕ) (i : ι) :
    bcost r X (pile seeded mark xs i) = loadA r seeded xs i := by
  rw [bcost_pile]
  unfold loadA
  split_ifs <;> simp [icost]

/-- **Lemma 5 (Marking).** For `r ≥ 2`, after any run of the filling rule, giving the `b`
shortest seeded piles to group `B`, the remaining piles to group `A`, and marking `y` seeds on
piles of size at least `K` (the largest size given to `B`) as `Y`, yields an allocation that is
EFX for every owner. It uses `T` seeds, of which `T - y` become `H`, and `∑ xs` copies of `X`. -/
theorem marking (hr : 2 ≤ r) {xs : ι → ℕ} (hR : Reach r seeded xs) (b y : ℕ) (hb1 : 1 ≤ b)
    (hbT : b ≤ (Finset.univ.filter seeded).card)
    (hy : y + b ≤ (Finset.univ.filter seeded).card + 1) :
    ∃ Bset mark : Finset ι,
      Bset ⊆ Finset.univ.filter seeded ∧ Bset.card = b ∧
      mark ⊆ Finset.univ.filter seeded ∧ mark.card = y ∧
      ∀ i k, ∀ e ∈ pile seeded mark xs i,
        bcost r (native (if i ∈ Bset then Ty.B else Ty.A))
            ((pile seeded mark xs i).erase e) ≤
          bcost r (native (if i ∈ Bset then Ty.B else Ty.A)) (pile seeded mark xs k) := by
  obtain ⟨I1, I2, I3⟩ := hR.inv hr
  set S := Finset.univ.filter seeded
  obtain ⟨Bset, hBS, hBc, hBshort⟩ := exists_shortest S xs b hbT
  have hBne : Bset.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨iB, hiB, hmax⟩ := Finset.exists_max_image Bset xs hBne
  set Kx := xs iB
  -- candidates for marking: seeded piles with at least `Kx` copies of `X`
  set C := S.filter (fun k => Kx ≤ xs k)
  have hCcard : y ≤ C.card := by
    have hsub : insert iB (S \ Bset) ⊆ C := by
      intro k hk
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact Finset.mem_filter.mpr ⟨hBS hiB, le_rfl⟩
      · rw [Finset.mem_sdiff] at hk
        exact Finset.mem_filter.mpr ⟨hk.1, hBshort iB hiB k hk.1 hk.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hiB),
      Finset.card_sdiff_of_subset hBS] at this
    omega
  obtain ⟨mark, hmC, hmc⟩ := Finset.exists_subset_card_eq hCcard
  have hmS : mark ⊆ S := hmC.trans (Finset.filter_subset _ _)
  refine ⟨Bset, mark, hBS, hBc, hmS, hmc, ?_⟩
  have hseeded : ∀ i, i ∈ S ↔ seeded i := fun i => by simp [S]
  intro i k e he
  rw [bcost_erase _ he]
  have hr1 : (1 : ℝ) ≤ r := by linarith
  by_cases hiBset : i ∈ Bset
  · -- a `B` owner
    simp only [hiBset, if_true, native]
    have hsi : seeded i := (hseeded i).1 (hBS hiBset)
    have hxi : xs i ≤ Kx := hmax i hiBset
    -- trimmed cost at most `xs i * r`
    have own : bcost r Y (pile seeded mark xs i) - icost r Y e ≤ (xs i : ℝ) * r := by
      rw [bcost_pile]
      simp only [hsi, if_true]
      have hseed : icost r Y (if i ∈ mark then Y else H) ≤ icost r Y e := by
        unfold pile at he
        simp only [hsi, if_true, List.singleton_append, List.mem_cons,
          List.mem_replicate] at he
        rcases he with rfl | ⟨-, rfl⟩
        · exact le_rfl
        · split_ifs <;> simp [icost]; linarith
      have : icost r Y X = r := by simp [icost]
      rw [this]; linarith
    -- every rival costs at least `Kx * r`
    have rival : (Kx : ℝ) * r ≤ bcost r Y (pile seeded mark xs k) := by
      rw [bcost_pile]
      have hX : icost r Y X = r := by simp [icost]
      rw [hX]
      by_cases hsk : seeded k
      · simp only [hsk, if_true]
        by_cases hmk : k ∈ mark
        · simp only [hmk, if_true, icost]
          have : Kx ≤ xs k := (Finset.mem_filter.mp (hmC hmk)).2
          have : (Kx : ℝ) ≤ xs k := by exact_mod_cast this
          nlinarith
        · simp only [hmk, if_false, icost, reduceCtorEq, if_false]
          have : Kx ≤ xs k + 1 := I2 iB k ((hseeded iB).1 (hBS hiB)) hsk
          have : (Kx : ℝ) ≤ xs k + 1 := by exact_mod_cast this
          nlinarith
      · simp only [hsk, if_false, zero_add]
        by_cases hK : 1 ≤ Kx
        · have := I3 iB k ((hseeded iB).1 (hBS hiB)) hsk hK
          have : (Kx : ℝ) ≤ xs k := by exact_mod_cast (by omega : Kx ≤ xs k)
          nlinarith
        · have : Kx = 0 := by omega
          rw [this]; simp; positivity
    have : (xs i : ℝ) * r ≤ Kx * r := by
      have : (xs i : ℝ) ≤ Kx := by exact_mod_cast hxi
      nlinarith
    linarith
  · -- an `A` owner: the scheduling invariant, since `A`-costs ignore the marking
    simp only [hiBset, if_false, native]
    rw [bcostA_pile, bcostA_pile]
    unfold pile at he
    by_cases hX : e = X
    · subst hX
      have hxi : 1 ≤ xs i := by
        split_ifs at he <;> simp [List.mem_replicate] at he <;> omega
      have : icost r X X = 1 := by simp [icost]
      rw [this]; exact I1 i k hxi
    · -- deleting the seed, of `A`-cost `r`
      have hsi : seeded i := by
        by_contra hsi; simp [hsi, List.mem_replicate, hX] at he
      have hce : icost r X e = r := by simp [icost, hX]
      rw [hce]
      have hk0 : 0 ≤ loadA r seeded xs k := by
        unfold loadA; split_ifs <;> positivity
      by_cases hxi : 1 ≤ xs i
      · have := I1 i k hxi; linarith
      · have : xs i = 0 := by omega
        simp only [loadA, hsi, if_true, this, Nat.cast_zero, add_zero]
        simp only [sub_self]; exact hk0

end EFXMarking

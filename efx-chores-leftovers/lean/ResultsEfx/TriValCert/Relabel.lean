/-
The item-relabeling WLOG.

The symmetry-broken encoder fixes agent `a`'s cost row to be nondecreasing.  That
is sound because relabeling the chores is a symmetry of chores-EFX: permuting the
items of every cost row and of the allocation together preserves the EFX
predicate, and every row can be sorted by some permutation.  This file proves
both halves, so the reduction is machine-checked rather than asserted in prose.

`exists_isEFX_of_sorted_row` is the statement the sweep actually uses: to decide
EFX existence for *all* cost profiles it suffices to decide it for those whose
chosen agent's row is monotone.
-/
import ResultsEfx.TriValCert.Basic
import Mathlib.Data.Fin.Tuple.Sort

namespace TriValCert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Relabel the chores of every cost row by a permutation. -/
def relabelCost (c : Fin n → ι → ℝ) (σ : Equiv.Perm ι) : Fin n → ι → ℝ :=
  fun i x => c i (σ x)

@[simp] lemma relabelCost_apply (c : Fin n → ι → ℝ) (σ : Equiv.Perm ι) (i : Fin n) (x : ι) :
    relabelCost c σ i x = c i (σ x) := rfl

/-- Pushing a relabeled bundle forward along the permutation recovers the original. -/
lemma image_bundle_comp (A : ι → Fin n) (σ : Equiv.Perm ι) (t : Fin n) :
    (bundle (fun x => A (σ x)) t).image σ = bundle A t := by
  ext y
  simp only [Finset.mem_image, mem_bundle]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨σ.symm y, by simpa using hy, by simp⟩

/-- Cost is invariant under relabeling, once the bundle is pushed forward. -/
lemma cost_relabel (c : Fin n → ι → ℝ) (σ : Equiv.Perm ι) (i : Fin n) (S : Finset ι) :
    cost (relabelCost c σ) i S = cost c i (S.image σ) := by
  rw [cost, cost, Finset.sum_image (by intro x _ y _ h; exact σ.injective h)]
  rfl

lemma image_erase (σ : Equiv.Perm ι) (S : Finset ι) (g : ι) :
    (S.erase g).image σ = (S.image σ).erase (σ g) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxg, hxS⟩, rfl⟩
    exact ⟨fun h => hxg (σ.injective h), x, hxS, rfl⟩
  · rintro ⟨hy, x, hxS, rfl⟩
    exact ⟨x, ⟨fun h => hy (by rw [h]), hxS⟩, rfl⟩

/--
**Chores-EFX is invariant under relabeling the chores.**  Permuting every cost
row by `σ` and the allocation by the same `σ` changes nothing.
-/
theorem isEFX_relabel (c : Fin n → ι → ℝ) (σ : Equiv.Perm ι) (A : ι → Fin n) :
    IsEFX (relabelCost c σ) (fun x => A (σ x)) ↔ IsEFX c A := by
  constructor
  · intro h i j g hg
    have hg' : σ.symm g ∈ bundle (fun x => A (σ x)) i := by
      simp only [mem_bundle] at hg ⊢
      simpa using hg
    have := h i j (σ.symm g) hg'
    rwa [cost_relabel, cost_relabel, image_erase, image_bundle_comp, image_bundle_comp,
      Equiv.apply_symm_apply] at this
  · intro h i j g hg
    rw [cost_relabel, cost_relabel, image_erase, image_bundle_comp, image_bundle_comp]
    exact h i j (σ g) (by simpa using hg)

/-- EFX *existence* is invariant under relabeling the chores. -/
theorem exists_isEFX_relabel (c : Fin n → ι → ℝ) (σ : Equiv.Perm ι) :
    (∃ A, IsEFX (relabelCost c σ) A) ↔ ∃ A, IsEFX c A := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun x => A (σ.symm x), ?_⟩
    rw [← isEFX_relabel c σ]
    simpa using hA
  · rintro ⟨A, hA⟩
    exact ⟨fun x => A (σ x), (isEFX_relabel c σ A).2 hA⟩

/--
**The item-relabeling WLOG used by the symmetry-broken encoder.**

If every cost profile whose agent-`a` row is nondecreasing admits a complete
chores-EFX allocation, then so does every cost profile.  Sorting agent `a`'s row
is therefore a sound restriction of the search space, not an assumption.
-/
theorem exists_isEFX_of_sorted_row {m : ℕ} (a : Fin n)
    (H : ∀ c : Fin n → Fin m → ℝ, Monotone (c a) → ∃ A, IsEFX c A)
    (c : Fin n → Fin m → ℝ) : ∃ A, IsEFX c A := by
  have hmono : Monotone (relabelCost c (Tuple.sort (c a)) a) :=
    Tuple.monotone_sort (c a)
  exact (exists_isEFX_relabel c (Tuple.sort (c a))).1
    (H (relabelCost c (Tuple.sort (c a))) hmono)

end TriValCert

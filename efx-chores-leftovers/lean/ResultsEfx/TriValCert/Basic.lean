/-
Basic definitions for the common tri-valued chores-EFX certificate.

Agents are `Fin n`, items are an arbitrary finite type `ι`, and an allocation is
a total function `ι → Fin n`, so allocations are automatically complete and the
bundles automatically partition the items.
-/
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field

namespace TriValCert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The bundle allocation `A` gives to agent `t`. -/
def bundle (A : ι → Fin n) (t : Fin n) : Finset ι :=
  Finset.univ.filter fun x => A x = t

@[simp] lemma mem_bundle {A : ι → Fin n} {t : Fin n} {x : ι} :
    x ∈ bundle A t ↔ A x = t := by
  simp [bundle]

lemma bundle_disjoint {A : ι → Fin n} {s t : Fin n} (h : s ≠ t) :
    Disjoint (bundle A s) (bundle A t) := by
  rw [Finset.disjoint_left]
  intro x hs ht
  rw [mem_bundle] at hs ht
  exact h (hs ▸ ht ▸ rfl)

/-- The bundles partition the items. -/
lemma sum_card_bundle (A : ι → Fin n) :
    ∑ t, (bundle A t).card = Fintype.card ι := by
  rw [← Finset.card_univ (α := ι)]
  exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (A x))).symm

/-- Two distinct bundles together cannot exceed the whole item set. -/
lemma card_bundle_add_card_bundle_le {A : ι → Fin n} {i j : Fin n} (hij : i ≠ j) :
    (bundle A i).card + (bundle A j).card ≤ Fintype.card ι := by
  have hsub : (bundle A i) ∪ (bundle A j) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint (bundle_disjoint hij), Finset.card_univ] at this

/-- Three pairwise distinct bundles together cannot exceed the whole item set. -/
lemma card_bundle_add_card_bundle_add_card_bundle_le {A : ι → Fin n} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (bundle A i).card + (bundle A j).card + (bundle A k).card ≤ Fintype.card ι := by
  have hd : Disjoint ((bundle A i) ∪ (bundle A j)) (bundle A k) :=
    Finset.disjoint_union_left.2 ⟨bundle_disjoint hik, bundle_disjoint hjk⟩
  have := Finset.card_le_card (Finset.subset_univ
    (((bundle A i) ∪ (bundle A j)) ∪ (bundle A k)))
  rwa [Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (bundle_disjoint hij), Finset.card_univ] at this

/-- Additive cost of a bundle for agent `i`. -/
def cost (c : Fin n → ι → ℝ) (i : Fin n) (S : Finset ι) : ℝ := ∑ x ∈ S, c i x

@[simp] lemma cost_empty (c : Fin n → ι → ℝ) (i : Fin n) : cost c i ∅ = 0 := by
  simp [cost]

lemma cost_pos {c : Fin n → ι → ℝ} (hc : ∀ i x, 0 < c i x) (i : Fin n) {S : Finset ι}
    (hS : S.Nonempty) : 0 < cost c i S :=
  Finset.sum_pos (fun x _ => hc i x) hS

/--
Chores-EFX for a complete allocation: after removing any single chore from the
envier's own bundle, the envier weakly prefers its own remaining bundle.

Under strictly positive costs the EFX0 and EFX+ variants coincide, so this single
definition covers both.
-/
def IsEFX (c : Fin n → ι → ℝ) (A : ι → Fin n) : Prop :=
  ∀ i j : Fin n, ∀ g ∈ bundle A i, cost c i ((bundle A i).erase g) ≤ cost c i (bundle A j)

end TriValCert

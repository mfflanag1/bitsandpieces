import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L06_cap_present
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L15: `sum_qp`

Group: forms. Difficulty guess: medium. Uses: `cap_present` (L06_cap_present), `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Budget identity: `q Σ_i p_i^q = Z(q) - g(q)` with `Z = Σ_i z_i^q`.

**Proof hint.** Paper l. 861–866. `Σ_i zq_i = Σ_P wt P Σ_i capC (Wsel P) i`; split `Σ_i = Σ_{i∈P} + Σ_{i∉P}`; the first part is `Fm(b_P)` (`cap_present`), which gives `gq`. For the second, `sum_comm` to `Σ_i Σ_{P ∌ i}`; the sets `P ⊆ univ` with `i ∉ P` are exactly `(univ.erase i).powerset` (`Finset.filter` / `mem_powerset`, `subset_erase_iff`), and on them `wt univ P q = q * wt (univ.erase i) P q`. -/
theorem sum_qp {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (q : ℝ) :
    ∑ i, q * pq φ b i q = ∑ i, zq φ b i q - gq φ b q := by
  have hw2 : ∀ i : ι, ∀ S ∈ (univ.erase i).powerset,
      wt univ (insert i S) q = (1 - q) * wt (univ.erase i) S q := by
    intro i S hS
    have hiS : i ∉ S := fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
    have hsS : S.card ≤ (univ.erase i).card := card_le_card (mem_powerset.1 hS)
    have hcard : (univ.erase i).card + 1 = (univ : Finset ι).card := by
      rw [card_erase_of_mem (mem_univ i)]
      have := card_pos.2 ⟨i, mem_univ i⟩
      omega
    have hcI : (insert i S).card = S.card + 1 := card_insert_of_notMem hiS
    unfold wt
    rw [hcI, ← hcard,
      show (univ.erase i).card + 1 - (S.card + 1) = (univ.erase i).card - S.card by omega,
      pow_succ]
    ring
  have hz : ∀ i : ι, zq φ b i q = ∑ S ∈ (univ.erase i).powerset, wt (univ.erase i) S q *
      (q * capC φ b (Wsel φ b S) i + (1 - q) * capC φ b (Wsel φ b (insert i S)) i) := by
    intro i
    have hu : (univ : Finset ι) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
    have hsplit := Finset.sum_powerset_insert (s := univ.erase i) (a := i)
      (notMem_erase i univ) (fun P => wt univ P q * capC φ b (Wsel φ b P) i)
    rw [← hu] at hsplit
    unfold zq
    rw [hsplit, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hiS : i ∉ S := fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
    have w1 : wt univ S q = q * wt (univ.erase i) S q := by
      have hsS : S.card ≤ (univ.erase i).card := card_le_card (mem_powerset.1 hS)
      have hcard : (univ.erase i).card + 1 = (univ : Finset ι).card := by
        rw [card_erase_of_mem (mem_univ i)]
        have := card_pos.2 ⟨i, mem_univ i⟩
        omega
      unfold wt
      rw [← hcard, show (univ.erase i).card + 1 - S.card = ((univ.erase i).card - S.card) + 1 by omega,
        pow_succ]
      ring
    rw [w1, hw2 i S hS]
    ring
  have hi : ∀ i : ι, zq φ b i q - q * pq φ b i q
      = ∑ S ∈ (univ.erase i).powerset, wt univ (insert i S) q * capC φ b (Wsel φ b (insert i S)) i := by
    intro i
    rw [hz i]
    unfold pq
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    rw [hw2 i S hS]
    ring
  have h1 : ∀ i : ι, ∑ S ∈ (univ.erase i).powerset,
      wt univ (insert i S) q * capC φ b (Wsel φ b (insert i S)) i
      = ∑ P ∈ ((univ : Finset ι).powerset).filter (fun P => i ∈ P),
          wt univ P q * capC φ b (Wsel φ b P) i := by
    intro i
    refine sum_nbij' (fun S => insert i S) (fun P => P.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact mem_filter.2 ⟨mem_powerset.2 (subset_univ _), mem_insert_self _ _⟩
    · intro P _
      exact mem_powerset.2 (erase_subset_erase i (subset_univ _))
    · intro S hS
      exact erase_insert (fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl)
    · intro P hP
      exact insert_erase (mem_filter.1 hP).2
    · intro S _
      rfl
  have hD : ∑ i, ∑ S ∈ (univ.erase i).powerset,
      wt univ (insert i S) q * capC φ b (Wsel φ b (insert i S)) i
      = ∑ P ∈ (univ : Finset ι).powerset, ∑ i ∈ P, wt univ P q * capC φ b (Wsel φ b P) i := by
    simp only [h1]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_ite_mem, univ_inter]
  have hgq_eq : ∑ P ∈ (univ : Finset ι).powerset, ∑ i ∈ P, wt univ P q * capC φ b (Wsel φ b P) i
      = gq φ b q := by
    unfold gq
    refine sum_congr rfl fun P _ => ?_
    rw [← mul_sum, cap_present φ hb P]
  have hkey : ∑ i, (zq φ b i q - q * pq φ b i q) = gq φ b q := by
    rw [Finset.sum_congr rfl (fun i _ => hi i), hD, hgq_eq]
  rw [sum_sub_distrib] at hkey
  linarith

end Withholding.Skel

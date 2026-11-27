import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L18_wt_hasDeriv
import WithholdingNetworks.Skel.L16_reindex_insert
import WithholdingNetworks.Skel.L17_reindex_count

/-!
# Lemma L19: `g_hasDeriv`

Group: forms. Difficulty guess: hard. Uses: `wt_hasDeriv` (L18_wt_hasDeriv), `reindex_insert` (L16_reindex_insert), `reindex_count` (L17_reindex_count).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `g'(q) = -Σ_i m_i^q` (paper l. 866, `Σ_i m_i^q = -g'`).

**Proof hint.** `HasDerivAt.sum` of `wt_hasDeriv` times the constants `Fm(b_P)` gives `g' = Σ_P Fm(b_P)·[(n-|P|) q^(n-|P|-1)(1-q)^|P| - |P| q^(n-|P|)(1-q)^(|P|-1)]`, `n = card ι`. On the other side, `Σ_i mq_i = Σ_i Σ_{S⊆univ∖i} wt(univ∖i) S q · Fm(b_S + b_i) - Σ_i Σ_S wt(univ∖i) S q · Fm(b_S)`; here `wt (univ.erase i) S q = q^(n-1-|S|)(1-q)^|S|` (`card_erase_of_mem`), and `aggS b S + b i = aggS b (insert i S)`. Apply `reindex_insert` with `c s = q^(n-1-s)(1-q)^s` (for `|P| ≥ 1`, `n-1-(|P|-1) = n-|P|`; the `|P| = 0` term has coefficient 0) and `reindex_count`. Then `HasDerivAt.congr_deriv`/`convert` and `ring`. -/
theorem g_hasDeriv {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    (b : ι → Fin d → ℝ) (q : ℝ) :
    HasDerivAt (gq φ b) (-∑ i, mq φ b i q) q := by
  have hcard : ∀ i : ι, (univ.erase i).card = Fintype.card ι - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have hwE : ∀ i : ι, ∀ S : Finset ι, wt (univ.erase i) S q
      = q ^ (Fintype.card ι - 1 - S.card) * (1 - q) ^ S.card := fun i S => by
    unfold wt
    rw [hcard i]
  have hagg_ins : ∀ i : ι, ∀ S : Finset ι, i ∉ S → aggS b (insert i S) = aggS b S + b i := by
    intro i S hiS
    unfold aggS
    rw [Finset.sum_insert hiS, add_comm]
  have hmq : ∀ i : ι, mq φ b i q = ∑ S ∈ (univ.erase i).powerset,
      q ^ (Fintype.card ι - 1 - S.card) * (1 - q) ^ S.card * Fm φ (aggS b (insert i S))
      - ∑ S ∈ (univ.erase i).powerset,
      q ^ (Fintype.card ι - 1 - S.card) * (1 - q) ^ S.card * Fm φ (aggS b S) := by
    intro i
    unfold mq
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => (mem_erase.1 (mem_powerset.1 hS h)).1 rfl
    rw [hwE i S, hagg_ins i S hiS]
    ring
  have hsum_mq : ∑ i, mq φ b i q
      = ∑ P ∈ (univ : Finset ι).powerset, (P.card : ℝ) * (q ^ (Fintype.card ι - 1 - (P.card - 1))
          * (1 - q) ^ (P.card - 1)) * Fm φ (aggS b P)
        - ∑ P ∈ (univ : Finset ι).powerset, ((Fintype.card ι - P.card : ℕ) : ℝ)
          * ((q ^ (Fintype.card ι - 1 - P.card) * (1 - q) ^ P.card) * Fm φ (aggS b P)) := by
    simp only [hmq]
    rw [sum_sub_distrib]
    congr 1
    · exact reindex_insert (fun P => Fm φ (aggS b P))
        (fun s => q ^ (Fintype.card ι - 1 - s) * (1 - q) ^ s)
    · exact reindex_count
        (fun S => q ^ (Fintype.card ι - 1 - S.card) * (1 - q) ^ S.card * Fm φ (aggS b S))
  unfold gq
  have hd := HasDerivAt.fun_sum (u := (univ : Finset ι).powerset) (x := q)
    (fun P _ => (wt_hasDeriv univ P q).mul_const (Fm φ (aggS b P)))
  refine hd.congr_deriv ?_
  rw [hsum_mq, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun P _ => ?_
  simp only [Finset.card_univ]
  have hk : P.card ≤ Fintype.card ι := card_le_univ P
  generalize hkdef : P.card = k at hk ⊢
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e1 : Fintype.card ι - 1 - m = Fintype.card ι - (m + 1) := by omega
    have e2 : Fintype.card ι - (m + 1) - 1 = Fintype.card ι - 1 - (m + 1) := by omega
    simp only [Nat.add_sub_cancel, e1, e2]
    push_cast
    ring

end Withholding.Skel

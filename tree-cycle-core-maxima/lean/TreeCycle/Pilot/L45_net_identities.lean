import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon

/-!
# Pilot lemma L45: `net_identities`

Group: network. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L45_net_identities.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `lem:network`(a): for sector `K`, `g = a + (additive)`; for interior sectors, since `|S| = |Y| - |Z ∩ Y|`, `g` differs from `h = f·a` by an additive term and a constant.

**Proof hint.** (1) `Z ⊆ X` so `Z ∩ X = Z`; `uLast P w Z = -P|Z| + maxOr0 Z _`; `Finset.sum_const`,
`nsmul_eq_mul`; `ring`. (2) `B = Z ∩ X`, `S = Y \ Z`; `|S| = |Y| - |Z ∩ Y|` (`Finset.card_sdiff`
with `Z ∩ Y ⊆ Y`, `Finset.inter_comm`), `S.Nonempty ↔ ¬ Y ⊆ Z` (`Finset.sdiff_nonempty`).
`Σ_(e∈Z) (if e ∈ X then -P else P) = -P|Z ∩ X| + P|Z ∩ Y|` (`Finset.sum_ite`,
`Finset.filter_mem_eq_inter`, and `Z.filter (· ∉ X) = Z ∩ Y` from `Z ⊆ X ∪ Y`, disjointness).
Combine with `push_cast; ring`. -/
theorem net_identities {α : Type*} [DecidableEq α] (P : ℚ) (w : α → ℚ) (X Y : Finset α) :
    (∀ Z ⊆ X, gOf X ∅ (fun B _ => uLast P w B) Z =
        maxOr0 (Z ∩ X) (fun x => P + w x) + ∑ e ∈ Z, (fun _ => -P) e + 0) ∧
      (Disjoint X Y → ∀ Z ⊆ X ∪ Y, gOf X Y (uInterior P w) Z =
        fa X Y (fun x => 2 * P + w x) Z + ∑ e ∈ Z, (fun e => if e ∈ X then -P else P) e +
          -P * (Y.card : ℚ)) := by
  constructor
  · intro Z hZ
    have hZX : Z ∩ X = Z := Finset.inter_eq_left.mpr hZ
    simp only [gOf, hZX, uLast, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro hXY Z hZ
    have hfilt1 : Z.filter (fun e => e ∈ X) = Z ∩ X := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_inter]
    have hfilt2 : Z.filter (fun e => ¬ e ∈ X) = Z ∩ Y := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨he, hx⟩
        exact ⟨he, (Finset.mem_union.mp (hZ he)).resolve_left hx⟩
      · rintro ⟨he, hy⟩
        exact ⟨he, fun hx => Finset.disjoint_left.mp hXY hx hy⟩
    have hsum : ∑ e ∈ Z, (if e ∈ X then -P else P) =
        -P * ((Z ∩ X).card : ℚ) + P * ((Z ∩ Y).card : ℚ) := by
      rw [Finset.sum_ite, hfilt1, hfilt2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
      ring
    have hcardY : ((Y \ Z).card : ℚ) + ((Z ∩ Y).card : ℚ) = (Y.card : ℚ) := by
      have h := Finset.card_sdiff_add_card_inter Y Z
      rw [Finset.inter_comm] at h
      exact_mod_cast h
    simp only [gOf, fa, uInterior]
    rw [hsum]
    by_cases hYZ : Y ⊆ Z
    · have hemp : Y \ Z = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hYZ
      have hn : ¬ (Y \ Z).Nonempty := by
        rw [hemp]
        exact Finset.not_nonempty_empty
      rw [if_neg hn, if_pos hYZ]
      linear_combination (-P) * hcardY
    · have hn : (Y \ Z).Nonempty := Finset.sdiff_nonempty.mpr hYZ
      rw [if_pos hn, if_neg hYZ]
      linear_combination (-P) * hcardY

end TriMarket.Pilot

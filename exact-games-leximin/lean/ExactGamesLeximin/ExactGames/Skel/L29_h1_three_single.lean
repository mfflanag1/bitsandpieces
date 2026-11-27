import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L25_h1_setup
import ExactGamesLeximin.ExactGames.Skel.L26_h1_witness

/-!
# Lemma L29: `h1_three_single`

Group: sec5. Uses: `h1_setup` (L25_h1_setup), `h1_witness` (L26_h1_witness).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 5.2, `m = 3`, first case (l. 753–758): some `Q_i` is a singleton `{j}`; weights `1` on `T_i = {r, j}` and on `T_j = {r} ∪ Q_j`.

**Proof hint.** `z` from `h1_witness`. Tightness and `z r = 0`: `z j ≥ φ r + φ j` and `xs z Q ≥ φ r + xs φ Q`. As `j ∉ Q` and `insert j Q ⊆ L`, `z j + xs z Q ≤ xs z L = φ r + xs φ L` (`z ≥ 0`). Hence `φ r ≤ xs φ (L \ insert j Q)`. `insert j Q` has `≥ 2` elements and `L` has 3, so `L \ insert j Q` is empty or a singleton `{k}` (`Finset.card_sdiff`); then `xs φ _ = 0 < φ r` or `= φ k < φ r` (`h1_setup`). -/
theorem h1_three_single {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : φ ∈ Core v) {L : Finset (Fin n)} {r : Fin n}
    (hcut : IsCut φ L {r}) (hL : L.card = 3) {j : Fin n} (hj : j ∈ L)
    (hTj : Tight v φ {r, j}) {Q : Finset (Fin n)} (hQ : Q ⊆ L.erase j) (hQne : Q.Nonempty)
    (hTQ : Tight v φ (insert r Q)) : False := by
  obtain ⟨hrL, hN, hall, hpos, _⟩ := h1_setup hz hφ hcut
  obtain ⟨z, zC, hzr, hzL, hznn⟩ := h1_witness hv hz hφ hrL hN
  have hjQ : j ∉ Q := fun h => (Finset.mem_erase.mp (hQ h)).1 rfl
  have hQL : Q ⊆ L := fun x hx => (Finset.mem_erase.mp (hQ hx)).2
  have hrQ : r ∉ Q := fun h => hrL (hQL h)
  have hrj : r ≠ j := fun h => hrL (by rw [h]; exact hj)
  have hsL : insert j Q ⊆ L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      exact hj
    · exact hQL h
  have hA : φ r + φ j ≤ z j := by
    have h1 : xs φ {r, j} = v {r, j} := hTj
    have h2 : v {r, j} ≤ xs z {r, j} := zC.2 {r, j}
    have h3 : xs z {r, j} = z r + z j := by
      unfold xs
      exact Finset.sum_pair hrj
    have h4 : xs φ {r, j} = φ r + φ j := by
      unfold xs
      exact Finset.sum_pair hrj
    linarith
  have hB : φ r + xs φ Q ≤ xs z Q := by
    have h1 : xs φ (insert r Q) = v (insert r Q) := hTQ
    have h2 : v (insert r Q) ≤ xs z (insert r Q) := zC.2 (insert r Q)
    have h3 : xs z (insert r Q) = z r + xs z Q := by
      unfold xs
      exact Finset.sum_insert hrQ
    have h4 : xs φ (insert r Q) = φ r + xs φ Q := by
      unfold xs
      exact Finset.sum_insert hrQ
    linarith
  have hC : xs z (insert j Q) = z j + xs z Q := by
    unfold xs
    exact Finset.sum_insert hjQ
  have hD : xs z (insert j Q) ≤ xs z L :=
    Finset.sum_le_sum_of_subset_of_nonneg hsL (fun i _ _ => hznn i)
  have hE : xs φ L = xs φ (insert j Q) + xs φ (L \ insert j Q) := by
    have e := Finset.sum_sdiff (f := φ) hsL
    unfold xs
    linarith
  have hF : xs φ (insert j Q) = φ j + xs φ Q := by
    unfold xs
    exact Finset.sum_insert hjQ
  have hcard : (L \ insert j Q).card ≤ 1 := by
    have e1 := Finset.card_sdiff_add_card_eq_card hsL
    have e2 := Finset.card_insert_of_notMem hjQ
    have e3 := Finset.card_pos.mpr hQne
    rw [hL] at e1
    omega
  have hRlt : xs φ (L \ insert j Q) < φ r := by
    rcases (show (L \ insert j Q).card = 0 ∨ (L \ insert j Q).card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      simpa [xs] using hpos
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      have hkR : k ∈ L \ insert j Q := by
        rw [hk]
        exact mem_singleton_self k
      have hkL : k ∈ L := (Finset.mem_sdiff.mp hkR).1
      have hk2 := (hall k hkL).2
      rw [hk]
      unfold xs
      rw [Finset.sum_singleton]
      exact hk2
  linarith

end ExactGames.Skel

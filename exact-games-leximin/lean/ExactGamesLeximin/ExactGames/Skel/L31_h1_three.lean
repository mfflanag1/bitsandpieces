import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L27_protector
import ExactGamesLeximin.ExactGames.Skel.L29_h1_three_single
import ExactGamesLeximin.ExactGames.Skel.L30_h1_three_full

/-!
# Lemma L31: `h1_three`

Group: sec5. Uses: `protector` (L27_protector), `h1_three_single` (L29_h1_three_single), `h1_three_full` (L30_h1_three_full).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 5.2, `m = 3` (l. 753–760).

**Proof hint.** For each `i ∈ L`, `protector` gives `Q_i ⊆ L.erase i` (2 elements) nonempty. If some `Q_i` has one element, `Q_i = {j}` (`Finset.card_eq_one`), `j ∈ L`, `insert r {j} = {r, j}`; apply `h1_three_single` with the `Q_j` of `protector`. Otherwise every `Q_i` has 2 elements, so `Q_i = L.erase i` (`Finset.eq_of_subset_of_card_le`); apply `h1_three_full`. Use `choose` on `protector`. -/
theorem h1_three {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : IsLmin v φ) {L : Finset (Fin n)} {r : Fin n}
    (hcut : IsCut φ L {r}) : L.card ≠ 3 := by
  intro hL3
  have prot := protector hz hφ hcut
  by_cases hsing : ∃ i ∈ L, ∃ Q ⊆ L.erase i, Q.Nonempty ∧ Q.card = 1 ∧ Tight v φ (insert r Q)
  · obtain ⟨i, hi, Q, hQ, hQne, hQ1, hTQ⟩ := hsing
    obtain ⟨j, hjQ⟩ := Finset.card_eq_one.mp hQ1
    have hjL : j ∈ L := by
      have hjmem : j ∈ L.erase i := hQ (by rw [hjQ]; exact mem_singleton_self j)
      exact (Finset.mem_erase.mp hjmem).2
    rw [hjQ] at hTQ
    obtain ⟨Q', hQ', hQ'ne, hTQ'⟩ := prot j hjL
    exact h1_three_single hv hz hφ.1 hcut hL3 hjL hTQ hQ' hQ'ne hTQ'
  · have hT2 : ∀ i ∈ L, Tight v φ (insert r (L.erase i)) := by
      intro i hi
      obtain ⟨Q, hQ, hQne, hTQ⟩ := prot i hi
      have hc1 : (L.erase i).card = 2 := by
        rw [Finset.card_erase_of_mem hi, hL3]
      have hQ1 : Q.card ≠ 1 := fun h1 => hsing ⟨i, hi, Q, hQ, hQne, h1, hTQ⟩
      have hQle : Q.card ≤ (L.erase i).card := Finset.card_le_card hQ
      have hQpos : 0 < Q.card := Finset.card_pos.mpr hQne
      have heq : Q = L.erase i := Finset.eq_of_subset_of_card_le hQ (by omega)
      rw [heq] at hTQ
      exact hTQ
    exact h1_three_full hv hz hφ.1 hcut hL3 hT2

end ExactGames.Skel

import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L25_h1_setup
import ExactGamesLeximin.ExactGames.Skel.L26_h1_witness

/-!
# Lemma L30: `h1_three_full`

Group: sec5. Uses: `h1_setup` (L25_h1_setup), `h1_witness` (L26_h1_witness).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 5.2, `m = 3`, second case (l. 758–760): `Q_i = L ∖ {i}` for all three `i`; weight `1/2` on each.

**Proof hint.** `L = {a, b, c}` (`Finset.card_eq_three`). With `z` from `h1_witness`: tightness of `insert r (L.erase i)` and `z r = 0` give `xs z (L.erase i) ≥ φ r + xs φ (L.erase i)` for `i = a, b, c`. Summing: `2 (z a + z b + z c) ≥ 3 φ r + 2 (φ a + φ b + φ c)`; with `z a + z b + z c = φ r + φ a + φ b + φ c` this gives `φ r ≤ 0`, contradicting `h1_setup`. -/
theorem h1_three_full {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : φ ∈ Core v) {L : Finset (Fin n)} {r : Fin n}
    (hcut : IsCut φ L {r}) (hL : L.card = 3)
    (hT : ∀ i ∈ L, Tight v φ (insert r (L.erase i))) : False := by
  obtain ⟨hrL, hN, _, hpos, _⟩ := h1_setup hz hφ hcut
  obtain ⟨z, zC, hzr, hzL, _⟩ := h1_witness hv hz hφ hrL hN
  have hsumE : ∀ w : Fin n → ℝ, ∑ i ∈ L, xs w (L.erase i) = 2 * xs w L := by
    intro w
    have hpt : ∀ i ∈ L, xs w (L.erase i) = xs w L - w i := fun i hi => by
      have h : xs w (L.erase i) + w i = xs w L := Finset.sum_erase_add L w hi
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, hL]
    unfold xs
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hi1 : ∀ i ∈ L, φ r + xs φ (L.erase i) ≤ xs z (L.erase i) := by
    intro i hi
    have hT' : xs φ (insert r (L.erase i)) = v (insert r (L.erase i)) := hT i hi
    have hrE : r ∉ L.erase i := fun h => hrL (Finset.mem_of_mem_erase h)
    have h2 := zC.2 (insert r (L.erase i))
    have e1 : xs z (insert r (L.erase i)) = z r + xs z (L.erase i) := by
      unfold xs
      exact Finset.sum_insert hrE
    have e2 : xs φ (insert r (L.erase i)) = φ r + xs φ (L.erase i) := by
      unfold xs
      exact Finset.sum_insert hrE
    linarith
  have hsum := Finset.sum_le_sum hi1
  rw [Finset.sum_add_distrib, Finset.sum_const, hsumE φ, hsumE z, hL] at hsum
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

end ExactGames.Skel

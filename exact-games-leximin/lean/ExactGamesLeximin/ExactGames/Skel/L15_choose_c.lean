import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L15: `choose_c`

Group: lex. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Lemma 4.1 (l. 492–502): choose, in the poorest stratum `B` on which `d` does not vanish, a player with the smallest (positive) `d`.

**Proof hint.** `D := L.filter (d · ≠ 0)` is nonempty; `Finset.exists_min_image D φ` gives the minimal level `μ`; then `Finset.exists_min_image (D.filter (φ · = μ)) d` gives `c`. For `k ∈ L` with `d k ≠ 0`: `φ c ≤ φ k`; if equal, `k` is in the second filter so `d c ≤ d k`. `d c > 0` since `d c ≥ 0` and `≠ 0`. -/
theorem choose_c {n : ℕ} {φ d : Fin n → ℝ} {L : Finset (Fin n)} (hL : ∀ i ∈ L, 0 ≤ d i)
    (hne : ∃ i ∈ L, d i ≠ 0) :
    ∃ c ∈ L, 0 < d c ∧ ∀ k ∈ L, d k ≠ 0 → φ c < φ k ∨ (φ c = φ k ∧ d c ≤ d k) := by
  classical
  obtain ⟨a, haL, hda⟩ := hne
  have hD : (L.filter (fun i => d i ≠ 0)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haL, hda⟩⟩
  obtain ⟨a', ha'D, ha'min⟩ := Finset.exists_min_image _ φ hD
  have hE : ((L.filter (fun i => d i ≠ 0)).filter (fun i => φ i = φ a')).Nonempty :=
    ⟨a', Finset.mem_filter.mpr ⟨ha'D, rfl⟩⟩
  obtain ⟨c, hcE, hcmin⟩ := Finset.exists_min_image _ d hE
  rw [Finset.mem_filter, Finset.mem_filter] at hcE
  obtain ⟨⟨hcL, hdc⟩, hφc⟩ := hcE
  refine ⟨c, hcL, lt_of_le_of_ne (hL c hcL) (Ne.symm hdc), ?_⟩
  intro k hkL hdk
  have hk : k ∈ L.filter (fun i => d i ≠ 0) := Finset.mem_filter.mpr ⟨hkL, hdk⟩
  rcases lt_or_eq_of_le (ha'min k hk) with h | h
  · left
    rw [hφc]
    exact h
  · right
    refine ⟨by rw [hφc]; exact h, hcmin k (Finset.mem_filter.mpr ⟨hk, h.symm⟩)⟩

end ExactGames.Skel

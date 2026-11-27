import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L21_exists_neg_on_L
import ExactGamesLeximin.ExactGames.Skel.L20_lmin_transfer
import ExactGamesLeximin.ExactGames.Skel.L33_m2h2_bound

/-!
# Lemma L34: `prop_m2_h2`

Group: sec5. Uses: `exists_neg_on_L` (L21_exists_neg_on_L), `lmin_transfer` (L20_lmin_transfer), `m2h2_bound` (L33_m2h2_bound).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 5.5** (l. 838–845) for `|H| = 2`: a cut with `|L| = |H| = 2` is tight. (Elementary proof: `exists_neg_on_L`, `lmin_transfer` and `m2h2_bound` replace the transport theorem; no zero-normalization needed.)

**Proof hint.** `L = {a, b}`, `H = {f, g}` (`Finset.card_eq_two`). `hv H` gives `z ∈ Core v`, `xs z H = v H < xs φ H`. `exists_neg_on_L` gives a player of `L` with `z < φ`; name it `a` (swap `a, b` otherwise; `Finset.pair_comm`). `lmin_transfer` with `φ b < φ f` and `φ b < φ g` (cut) gives tight `T₁ ∋ f`, `T₂ ∋ g` omitting `b`. `m2h2_bound`: `Δ(T₁) ≤ Δ_f`, `Δ(T₂) ≤ Δ_g`; tightness gives `Δ(T_i) ≥ 0`. So `0 ≤ Δ_f + Δ_g = xs z H - xs φ H < 0` (`Finset.sum_pair`). `¬ Tight v φ {f, g}` from `hs`. -/
theorem prop_m2_h2 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hφ : IsLmin v φ) {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hs : v H < xs φ H)
    (hL : L.card = 2) (hH : H.card = 2) : False := by
  obtain ⟨a0, b0, hab0, rfl⟩ := Finset.card_eq_two.mp hL
  obtain ⟨f, g, hfg, rfl⟩ := Finset.card_eq_two.mp hH
  obtain ⟨z, hz, hzH⟩ := hv {f, g} ⟨f, by simp⟩
  have hzH' : xs z {f, g} < xs φ {f, g} := by rw [hzH]; exact hs
  have hH' : ¬ Tight v φ {f, g} := fun h => hs.ne' h
  have hsumfg : xs z {f, g} - xs φ {f, g} = (z f - φ f) + (z g - φ g) := by
    simp only [xs, Finset.sum_pair hfg]; ring
  have main : ∀ a b, a ≠ b → IsCut φ {a, b} {f, g} → z a < φ a → False := by
    intro a b hab hcut' hza
    have hb_f : φ b < φ f :=
      hcut'.2.2.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) f
        (Finset.mem_insert_self f {g})
    have hb_g : φ b < φ g :=
      hcut'.2.2.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) g
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self g))
    obtain ⟨T1, hT1, hfT1, hbT1⟩ := lmin_transfer hφ hb_f
    obtain ⟨T2, hT2, hgT2, hbT2⟩ := lmin_transfer hφ hb_g
    have h1 := m2h2_bound hφ.1 hz hcut' hab hfg hza hzH' hH' hT1 (Or.inl rfl) hfT1 hbT1
    have h2 := m2h2_bound hφ.1 hz hcut' hab hfg hza hzH' hH' hT2 (Or.inr rfl) hgT2 hbT2
    have d1 : 0 ≤ xs z T1 - xs φ T1 := by
      have h := hz.2 T1
      have e : xs φ T1 = v T1 := hT1
      linarith
    have d2 : 0 ≤ xs z T2 - xs φ T2 := by
      have h := hz.2 T2
      have e : xs φ T2 = v T2 := hT2
      linarith
    linarith
  obtain ⟨i, hi, hzi⟩ := exists_neg_on_L hφ hcut hz hzH'
  rcases Finset.mem_insert.mp hi with h | h
  · rw [h] at hzi
    exact main a0 b0 hab0 hcut hzi
  · have hbi : i = b0 := Finset.mem_singleton.mp h
    rw [hbi] at hzi
    exact main b0 a0 hab0.symm (by rw [Finset.pair_comm]; exact hcut) hzi

end ExactGames.Skel

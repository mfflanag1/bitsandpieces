import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L21_exists_neg_on_L

/-!
# Lemma L22: `cor_m1`

Group: lex. Uses: `exists_neg_on_L` (L21_exists_neg_on_L).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Corollary 4.4** (l. 617–627): a slack cut of `φ = Lmin(v)` has at least two players in `L`. (Zero-normalization is not needed.)

**Proof hint.** By contradiction `L.card ≤ 1`; `L` nonempty so `L = {i}` (`Finset.card_eq_one`). `hv H hcut.2.1` gives `z ∈ Core v` with `xs z H = v H < xs φ H`. `exists_neg_on_L` gives `z i < φ i`. But `z i = v univ - xs z H > v univ - xs φ H = φ i` (`H = {i}ᶜ`, `Finset.sum_add_sum_compl`). -/
theorem cor_m1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v) (hφ : IsLmin v φ)
    {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hs : v H < xs φ H) : 2 ≤ L.card := by
  by_contra hlt
  push_neg at hlt
  have hcard1 : L.card = 1 := by
    have := Finset.card_pos.mpr hcut.1
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨z, hz, hzH⟩ := hv H hcut.2.1
  obtain ⟨k, hkL, hzk⟩ := exists_neg_on_L hφ hcut hz (by rw [hzH]; exact hs)
  have hki : k = i := by
    rw [hi] at hkL
    exact Finset.mem_singleton.mp hkL
  rw [hki] at hzk
  have hsum : ∀ w : Fin n → ℝ, xs w L + xs w H = xs w univ := fun w => by
    rw [hcut.2.2.1]
    exact Finset.sum_add_sum_compl L w
  have hw := hsum z
  have hp := hsum φ
  rw [hi] at hw hp
  unfold xs at hw hp
  simp only [Finset.sum_singleton] at hw hp
  have hz' : xs z univ = v univ := hz.1
  have hφ' : xs φ univ = v univ := hφ.1.1
  unfold xs at hz' hφ' hzH
  linarith

end ExactGames.Skel

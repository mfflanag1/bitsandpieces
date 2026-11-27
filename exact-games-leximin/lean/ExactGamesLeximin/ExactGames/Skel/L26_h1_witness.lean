import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L26: `h1_witness`

Group: sec5. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Lemma 5.1 (l. 734–741): `z ∈ Core(v)` with `z_r = 0`, so `z(L) = v(N) = γ + φ(L)`.

**Proof hint.** `hv {r} (singleton_nonempty r)` gives `z` with `xs z {r} = v {r} = 0`. `z ≥ 0` by `nonneg_of_core`. `xs z L = xs z univ - z r` (`hN`, `Finset.sum_insert hr`) `= v univ = xs φ univ = φ r + xs φ L`. -/
theorem h1_witness {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : φ ∈ Core v) {L : Finset (Fin n)} {r : Fin n} (hr : r ∉ L)
    (hN : insert r L = univ) :
    ∃ z ∈ Core v, z r = 0 ∧ xs z L = φ r + xs φ L ∧ ∀ k, 0 ≤ z k := by
  obtain ⟨z, zC, hzS⟩ := hv {r} (singleton_nonempty r)
  have h0 : v {r} = 0 := hz r
  have hzr : z r = 0 := by
    unfold xs at hzS
    simp only [Finset.sum_singleton] at hzS
    linarith
  have hz' : xs z univ = z r + xs z L := by
    rw [← hN]
    unfold xs
    exact Finset.sum_insert hr
  have hφ' : xs φ univ = φ r + xs φ L := by
    rw [← hN]
    unfold xs
    exact Finset.sum_insert hr
  have h1 : xs z univ = v univ := zC.1
  have h2 : xs φ univ = v univ := hφ.1
  refine ⟨z, zC, hzr, ?_, nonneg_of_core hz zC⟩
  linarith

end ExactGames.Skel

import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L10_link_ext

/-!
# Lemma L11: `link_pair`

Group: common. Uses: `link_ext` (L10_link_ext).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- l. 853–854: two players with positive pair worth lie in the same part.

**Proof hint.** `link_ext hz hadd (T := {i})` with `Finset.singleton_subset_iff.mpr hi`, `j ∉ {i}` from `hij`, and `v {i} = 0 < v {i, j} = v (insert j {i})` (`Finset.pair_comm`). -/
theorem link_pair {n : ℕ} {v : Finset (Fin n) → ℝ} (hz : ZeroNormalized v) {A : Finset (Fin n)}
    (hadd : ∀ S, v S = v (S ∩ A) + v (S ∩ Aᶜ)) {i j : Fin n} (hi : i ∈ A) (hij : i ≠ j)
    (hpos : 0 < v {i, j}) : j ∈ A := by
  have hlink : ∀ T : Finset (Fin n), T ⊆ A → j ∉ T → v T < v (insert j T) → j ∈ A := by
    intro T hTA hjT hlt
    by_contra hjA
    have hI1 : insert j T ∩ A = T := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxA⟩
        · exact absurd hxA hjA
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hTA hx⟩
    have hI2 : insert j T ∩ Aᶜ = {j} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hxA⟩
        · rfl
        · exact absurd (hTA hx) hxA
      · rintro rfl
        exact ⟨Or.inl rfl, hjA⟩
    have h3 := hadd (insert j T)
    rw [hI1, hI2, hz j, add_zero] at h3
    linarith
  have h0 : v {i} = 0 := hz i
  have hpair : insert j {i} = {i, j} := Finset.pair_comm j i
  apply hlink {i} (Finset.singleton_subset_iff.mpr hi)
  · exact fun h => hij (Finset.mem_singleton.mp h).symm
  · rw [h0, hpair]
    exact hpos

end ExactGames.Skel

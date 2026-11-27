import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L10: `link_ext`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- l. 852–856: in a zero-normalized game, a player `j` lies in the same part as a coalition `T` contained in one part whenever `v(T ∪ {j}) > v(T)`.

**Proof hint.** By contradiction `j ∉ A`. `hadd T` with `T ∩ A = T`, `T ∩ Aᶜ = ∅` gives `v ∅ = 0`. `hadd (insert j T)`: `(insert j T) ∩ A = T` and `(insert j T) ∩ Aᶜ = {j}` (`ext`; `simp`; use `hTA`, `hj`), so `v (insert j T) = v T + v {j} = v T` (`hz j`), contradicting `hlt`. -/
theorem link_ext {n : ℕ} {v : Finset (Fin n) → ℝ} (hz : ZeroNormalized v) {A : Finset (Fin n)}
    (hadd : ∀ S, v S = v (S ∩ A) + v (S ∩ Aᶜ)) {T : Finset (Fin n)} {j : Fin n} (hTA : T ⊆ A)
    (hj : j ∉ T) (hlt : v T < v (insert j T)) : j ∈ A := by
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

end ExactGames.Skel

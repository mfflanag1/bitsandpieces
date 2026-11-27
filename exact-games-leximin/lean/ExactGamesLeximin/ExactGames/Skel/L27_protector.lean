import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L20_lmin_transfer
import ExactGamesLeximin.ExactGames.Skel.L25_h1_setup

/-!
# Lemma L27: `protector`

Group: sec5. Uses: `lmin_transfer` (L20_lmin_transfer), `h1_setup` (L25_h1_setup).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- (`eq:protector`) (l. 711–719): for every `i ∈ L` a `φ`-tight coalition `T_i = {r} ∪ Q_i` with `∅ ≠ Q_i ⊆ L ∖ {i}`. (Derived from `lmin_transfer`, not from Lemma 4.2.)

**Proof hint.** `lmin_transfer hφ (φ i < φ r)` gives tight `T ∋ r`, `i ∉ T`. Take `Q = T.erase r`: `insert r Q = T` (`Finset.insert_erase`); `Q ⊆ L.erase i` since `T ⊆ univ = insert r L` (`h1_setup`). `Q` nonempty: otherwise `T = {r}` is tight, contradicting `h1_setup`. -/
theorem protector {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hz : ZeroNormalized v)
    (hφ : IsLmin v φ) {L : Finset (Fin n)} {r : Fin n} (hcut : IsCut φ L {r}) :
    ∀ i ∈ L, ∃ Q ⊆ L.erase i, Q.Nonempty ∧ Tight v φ (insert r Q) := by
  intro i hi
  have hlt : φ i < φ r := hcut.2.2.2 i hi r (mem_singleton_self r)
  obtain ⟨_, hN, _, _, hnt⟩ := h1_setup hz hφ.1 hcut
  obtain ⟨T, hT, hjT, hiT⟩ := lmin_transfer hφ hlt
  have hTeq : insert r (T.erase r) = T := Finset.insert_erase hjT
  have hsub : T.erase r ⊆ L.erase i := by
    intro q hq
    rw [Finset.mem_erase] at hq ⊢
    obtain ⟨hqr, hqT⟩ := hq
    refine ⟨fun h => hiT (by rw [← h]; exact hqT), ?_⟩
    have hqU : q ∈ insert r L := by
      rw [hN]
      exact mem_univ q
    rcases mem_insert.mp hqU with h | h
    · exact absurd h hqr
    · exact h
  have hne : (T.erase r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    apply hnt
    rw [hempty, Finset.insert_empty] at hTeq
    rw [hTeq]
    exact hT
  refine ⟨T.erase r, hsub, hne, ?_⟩
  rw [hTeq]
  exact hT

end ExactGames.Skel

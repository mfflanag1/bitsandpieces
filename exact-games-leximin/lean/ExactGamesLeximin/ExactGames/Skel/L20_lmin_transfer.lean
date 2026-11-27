import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L13_exists_small_t
import ExactGamesLeximin.ExactGames.Skel.L18_transfer_mem_core
import ExactGamesLeximin.ExactGames.Skel.L19_transfer_theta

/-!
# Lemma L20: `lmin_transfer`

Group: lex. Uses: `exists_small_t` (L13_exists_small_t), `transfer_mem_core` (L18_transfer_mem_core), `transfer_theta` (L19_transfer_theta).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- The egalitarian core property (l. 709–719, Arin–Iñarra): if `φ_i < φ_j` at `φ = Lmin(v)`, some `φ`-tight coalition contains `j` and not `i`. (The paper derives it from Lemma 4.2; this direct proof needs no LP duality.)

**Proof hint.** By contradiction: every `T ∋ j`, `T ∌ i` has `slack v φ T > 0` (`slack ≥ 0` from the core, `≠ 0` as not tight). `exists_small_t (univ.filter (fun T => j ∈ T ∧ i ∉ T)) (slack v φ) (fun _ => 1)` gives `t`; `ε = min t ((φ j - φ i)/2)`. Then `x = shift φ i j ε ∈ Core v` (`transfer_mem_core`), `θ(φ) < θ(x)` (`transfer_theta`), `x ≠ φ` (value at `i`), and `hφ.2 x` gives `θ(x) < θ(φ)`: `lt_asymm`. -/
theorem lmin_transfer {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hφ : IsLmin v φ)
    {i j : Fin n} (hij : φ i < φ j) : ∃ T, Tight v φ T ∧ j ∈ T ∧ i ∉ T := by
  classical
  by_contra hno
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hij
  have hpos : ∀ T ∈ univ.filter (fun T => j ∈ T ∧ i ∉ T), 0 < slack v φ T := by
    intro T hT
    rw [mem_filter] at hT
    have hnt : ¬ Tight v φ T := fun h => hno ⟨T, h, hT.2.1, hT.2.2⟩
    have hge : 0 ≤ slack v φ T := by
      have := hφ.1.2 T
      unfold slack
      linarith
    have hne0 : slack v φ T ≠ 0 := fun h => hnt (by
      unfold slack at h
      unfold Tight
      linarith)
    exact lt_of_le_of_ne hge (Ne.symm hne0)
  obtain ⟨t, ht, hsm⟩ := exists_small_t (univ.filter (fun T => j ∈ T ∧ i ∉ T))
    (slack v φ) (fun _ => 1) hpos
  have hε : 0 < min t ((φ j - φ i) / 2) := lt_min ht (by linarith)
  have hsl : ∀ T, j ∈ T → i ∉ T → min t ((φ j - φ i) / 2) ≤ slack v φ T := by
    intro T hjT hiT
    have h1 := hsm T (mem_filter.mpr ⟨mem_univ _, hjT, hiT⟩)
    have h2 : min t ((φ j - φ i) / 2) ≤ t := min_le_left _ _
    linarith
  have hcore := transfer_mem_core hφ.1 hne hε.le hsl
  have hθ := transfer_theta hne hε (by linarith [min_le_right t ((φ j - φ i) / 2)])
  have hne' : shift φ i j (min t ((φ j - φ i) / 2)) ≠ φ := by
    intro heq
    have h : shift φ i j (min t ((φ j - φ i) / 2)) i = φ i := congrFun heq i
    rw [show shift φ i j (min t ((φ j - φ i) / 2)) i = φ i + min t ((φ j - φ i) / 2) by
      simp [shift, hne]] at h
    linarith
  have hgt := hφ.2 _ hcore hne'
  exact lt_asymm hθ hgt

end ExactGames.Skel

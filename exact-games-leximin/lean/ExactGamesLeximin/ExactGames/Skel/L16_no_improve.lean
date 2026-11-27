import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L12_theta_lt_of_raise
import ExactGamesLeximin.ExactGames.Skel.L13_exists_small_t
import ExactGamesLeximin.ExactGames.Skel.L14_tangent_core
import ExactGamesLeximin.ExactGames.Skel.L15_choose_c

/-!
# Lemma L16: `no_improve`

Group: lex. Uses: `theta_lt_of_raise` (L12_theta_lt_of_raise), `exists_small_t` (L13_exists_small_t), `tangent_core` (L14_tangent_core), `choose_c` (L15_choose_c).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 4.1** (no improving direction below a cut, l. 487–502).

**Proof hint.** By contradiction, `choose_c` gives `c ∈ L`. Let `s = univ.filter (φ c < φ ·)`; `exists_small_t s (fun k => φ k - φ c) (fun k => d c - d k)` gives `t₁`; `tangent_core` gives `t₀`; `t = min t₀ t₁`, `x = φ + t d ∈ Core v`. Check `theta_lt_of_raise` for `x` at `c` (`φ c < x c` as `t d c > 0`): if `x k ≠ φ k` then `d k ≠ 0`; if `k ∈ H` then `φ k > φ c` (cut, `c ∈ L`, `H = Lᶜ`), so `k ∈ s` and `t (d c - d k) ≤ φ k - φ c`; if `k ∈ L`, `choose_c` gives `φ c < φ k` (same) or `φ c = φ k ∧ d c ≤ d k`. So `θ(φ) < θ(x)`; but `x ≠ φ` (at `c`) and `hφ.2 x` gives `θ(x) < θ(φ)`: `lt_asymm`. -/
theorem no_improve {n : ℕ} {v : Finset (Fin n) → ℝ} {φ d : Fin n → ℝ} (hφ : IsLmin v φ)
    {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hd : InTangent v φ d) (hL : ∀ i ∈ L, 0 ≤ d i) :
    ∀ i ∈ L, d i = 0 := by
  classical
  intro i0 hi0
  by_contra hne0
  obtain ⟨c, hcL, hdc, hc⟩ := choose_c hL ⟨i0, hi0, hne0⟩
  obtain ⟨t₁, ht₁, hsmall⟩ := exists_small_t (univ.filter (fun k => φ c < φ k))
    (fun k => φ k - φ c) (fun k => d c - d k) (fun k hk => by
      rw [mem_filter] at hk
      linarith [hk.2])
  obtain ⟨t₀, ht₀, hcore⟩ := tangent_core hφ.1 hd
  set t := min t₀ t₁ with ht_def
  have ht : 0 < t := lt_min ht₀ ht₁
  have htt₀ : t ≤ t₀ := min_le_left _ _
  have htt₁ : t ≤ t₁ := min_le_right _ _
  have hxcore := hcore t ht htt₀
  have htdc : 0 < t * d c := mul_pos ht hdc
  have key : ∀ k, d k ≠ 0 → φ c + t * d c ≤ φ k + t * d k := by
    intro k hdk
    rcases lt_or_ge (φ c) (φ k) with hlt | hle
    · have hks : k ∈ univ.filter (fun k => φ c < φ k) := mem_filter.mpr ⟨mem_univ _, hlt⟩
      have hb := hsmall k hks
      have hak : 0 < φ k - φ c := by linarith
      by_cases hpos : 0 ≤ d c - d k
      · have := mul_le_mul_of_nonneg_right htt₁ hpos
        linarith
      · have hneg : t * (d c - d k) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
        linarith
    · have hkL : k ∈ L := by
        by_contra hkL
        have hkH : k ∈ H := by
          rw [hcut.2.2.1]
          exact mem_compl.mpr hkL
        have := hcut.2.2.2 c hcL k hkH
        linarith
      rcases hc k hkL hdk with h1 | ⟨h1, h2⟩
      · linarith
      · have := mul_le_mul_of_nonneg_left h2 ht.le
        linarith
  have hxc : φ c < (fun k => φ k + t * d k) c := by
    show φ c < φ c + t * d c
    linarith
  have hraise : ∀ k, (fun k => φ k + t * d k) k ≠ φ k →
      (fun k => φ k + t * d k) c ≤ (fun k => φ k + t * d k) k := by
    intro k hk
    have hdk : d k ≠ 0 := fun h => hk (by simp [h])
    exact key k hdk
  have hlt := theta_lt_of_raise hxc hraise
  have hne_x : (fun k => φ k + t * d k) ≠ φ := by
    intro heq
    have h : φ c + t * d c = φ c := congrFun heq c
    linarith
  have hgt := hφ.2 _ hxcore hne_x
  exact lt_asymm hlt hgt

end ExactGames.Skel

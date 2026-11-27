import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L77: `F2_third_sum`

Group: fam2. Uses: `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2, Leximin (l. 936–938): 'Summing the latter over `k` …': `Σ_{κ∈K} x({p₁,a,b} ∪ K∖{κ}) = ρ(x_{p₁} + x_a + x_b + x(K)) - x(K)`.

**Proof hint.** For `κ ∈ K`: `xs x (cf n (third κ)) = X₀ + X_a + X_b + X_K - x_κ` where `X_• = xs x (cf n {•})`, `X_K = xs x (cf n K)` (`cf_set_facts`: `cf` of an insert/erase, `Finset.sum_insert`, `Finset.sum_erase_eq_sub`). Sum the hypotheses over `κ ∈ K` (`Finset.sum_le_sum`); `∑_{κ ∈ K} x_κ = X_K` (`cf_facts`), `∑_{κ∈K} 1 = ρ` (`card K = h - 2`, `Nat.cast_sub`). Reindex the sum over `κ ∈ K` (naturals) via `cf_facts` with `g κ = …`. -/
theorem F2_third_sum (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) (x : Fin (m + h) → ℝ)
    (h3 : ∀ κ ∈ F2.K m h, F2.D h * (2 * (h : ℝ) - 1) ≤ xs x (cf (m + h) (F2.third m h κ))) :
    F2.rho h * (F2.D h * (2 * (h : ℝ) - 1)) ≤
      F2.rho h * (xs x (cf (m + h) {0}) + xs x (cf (m + h) {m}) + xs x (cf (m + h) {m + 1}) +
        xs x (cf (m + h) (F2.K m h))) - xs x (cf (m + h) (F2.K m h)) := by
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hcardK : ((F2.K m h).card : ℝ) = F2.rho h := by
    have : (F2.K m h).card = h - 2 := by simp only [F2.K, Nat.card_Ico]; omega
    rw [this, Nat.cast_sub (by omega)]; unfold F2.rho; norm_num
  have hKlt : ∀ k ∈ F2.K m h, k < m + h := by
    intro k hk; simp only [F2.K, Finset.mem_Ico] at hk; omega
  have hnK1 : m + 1 ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnK0 : m ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnK00 : 0 ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin (m + h), g i.val = x i :=
    ⟨fun k => if hk : k < m + h then x ⟨k, hk⟩ else 0, fun i => by simp⟩
  have hcf : ∀ T : Finset ℕ, (∀ k ∈ T, k < m + h) → xs x (cf (m + h) T) = ∑ k ∈ T, g k := by
    intro T hT
    rw [← (cf_facts T hT).1 g]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hthird_lt : ∀ κ ∈ F2.K m h, ∀ k ∈ F2.third m h κ, k < m + h := by
    intro κ hκ k hk
    unfold F2.third at hk
    simp only [Finset.mem_insert, Finset.mem_erase] at hk
    rcases hk with rfl | rfl | rfl | ⟨_, hk⟩
    · omega
    · omega
    · omega
    · exact hKlt k hk
  have h3' : ∀ κ ∈ F2.K m h, F2.D h * (2 * (h : ℝ) - 1) ≤ ∑ k ∈ F2.third m h κ, g k := by
    intro κ hκ
    rw [← hcf _ (hthird_lt κ hκ)]
    exact h3 κ hκ
  have hsplit : ∀ κ ∈ F2.K m h, ∑ k ∈ F2.third m h κ, g k =
      g 0 + g m + g (m + 1) + (∑ k ∈ F2.K m h, g k - g κ) := by
    intro κ hκ
    have h0 : (0 : ℕ) ∉ insert m (insert (m + 1) ((F2.K m h).erase κ)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, hnK00, and_false, or_false]; omega
    have hm' : m ∉ insert (m + 1) ((F2.K m h).erase κ) := by
      simp only [Finset.mem_insert, Finset.mem_erase]
      intro hx; rcases hx with hx | hx
      · omega
      · exact hnK0 hx.2
    have hm1' : m + 1 ∉ (F2.K m h).erase κ := fun hx => hnK1 (Finset.mem_of_mem_erase hx)
    unfold F2.third
    rw [Finset.sum_insert h0, Finset.sum_insert hm', Finset.sum_insert hm1',
      ← Finset.sum_erase_eq_sub hκ]
    ring
  have hR : ∑ κ ∈ F2.K m h, (g 0 + g m + g (m + 1) + (∑ k ∈ F2.K m h, g k - g κ)) =
      F2.rho h * (g 0 + g m + g (m + 1) + ∑ k ∈ F2.K m h, g k) - ∑ k ∈ F2.K m h, g k := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcardK]
    ring
  have hsum := Finset.sum_le_sum h3'
  rw [Finset.sum_congr rfl hsplit, hR, Finset.sum_const, nsmul_eq_mul, hcardK] at hsum
  have e0 : xs x (cf (m + h) {0}) = g 0 := by
    rw [hcf {0} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]
    simp
  have em : xs x (cf (m + h) {m}) = g m := by
    rw [hcf {m} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]
    simp
  have em1 : xs x (cf (m + h) {m + 1}) = g (m + 1) := by
    rw [hcf {m + 1} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]
    simp
  have eK : xs x (cf (m + h) (F2.K m h)) = ∑ k ∈ F2.K m h, g k := hcf _ hKlt
  rw [e0, em, em1, eK]
  linarith

end ExactGames.Skel

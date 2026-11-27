import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L69_F2_core
import ExactGamesLeximin.ExactGames.Skel.L66_F2_total_uz
import ExactGamesLeximin.ExactGames.Skel.L67_F2_total_wpq
import ExactGamesLeximin.ExactGames.Skel.L70_F2_p2_ub
import ExactGamesLeximin.ExactGames.Skel.L71_F2_Hminus_lb
import ExactGamesLeximin.ExactGames.Skel.L74_F2_third_lb
import ExactGamesLeximin.ExactGames.Skel.L77_F2_third_sum
import ExactGamesLeximin.ExactGames.Skel.L76_F2_alg
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L78: `F2_stage1`

Group: fam2. Uses: `F2_core` (L69_F2_core), `F2_total_uz` (L66_F2_total_uz), `F2_total_wpq` (L67_F2_total_wpq), `F2_p2_ub` (L70_F2_p2_ub), `F2_Hminus_lb` (L71_F2_Hminus_lb), `F2_third_lb` (L74_F2_third_lb), `F2_third_sum` (L77_F2_third_sum), `F2_alg` (L76_F2_alg), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.2, Leximin (l. 929–942), stage 1: a core allocation with `x ≥ D 1_N` has `x = D` on `P`.

**Proof hint.** Common total `τ = D(m+2h)` (`F2_core`'s proof, or `F2_total_*`). From `envOf_bounds` + `cf_facts`: `x_{p₂} ≤ D` (`F2_p2_ub`, `S = cf {1}`), `x(cf (insert (m+1) K)) ≥ 2D(h-1)` and `x(cf (insert m K)) ≥ 2D(h-1)` (`F2_Hminus_lb`), `x(cf (third κ)) ≥ D(2h-1)` (`F2_third_lb`), summed by `F2_third_sum`. Split `xs x univ` over `{0}, {1}, Q, {m}, {m+1}, K` (`cf_set_facts`, `Finset.sum_union`). `XQ ≥ (m-2)D` from `x ≥ D` (`Finset.card_nsmul_le_sum`, `cf_facts`). `F2_alg` gives `x₀ = x₁ = D` and `XQ = (m-2)D`; `sum_pin` on `cf Q` gives `x = D` on `Q`. -/
theorem F2_stage1 (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    ∀ x ∈ Core (F2.game m h), (∀ i, F2.D h ≤ x i) → ∀ i : Fin (m + h), i.val < m → x i = F2.D h := by
  intro x hx hxD i hi
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcore := F2_core m h hm hh
  have hG : ∀ j, xs (F2.G m h j) univ = F2.game m h univ := fun j => (hcore.1 j).1
  have hphiTot : xs (F2.G m h (Sum.inl 2)) univ = F2.D h * (m + 2 * h) := by
    rw [← (F2_total_wpq m h hm hh).2.1]
    exact Fin.sum_univ_eq_sum_range (fun k => F2.phi m h k) (m + h)
  have htau : F2.game m h univ = F2.D h * (m + 2 * h) := by
    rw [← hG (Sum.inl 2)]; exact hphiTot
  have hτ : ∀ j, xs (F2.G m h j) univ = F2.D h * (m + 2 * h) := fun j => (hG j).trans htau
  have hEB := envOf_bounds (F2.G m h) hτ
  have hxU : xs x univ = F2.D h * (m + 2 * h) := hx.1.trans htau
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin (m + h), g i.val = x i :=
    ⟨fun k => if hk : k < m + h then x ⟨k, hk⟩ else 0, fun i => by simp⟩
  have hGcf : ∀ j (T : Finset ℕ), (∀ k ∈ T, k < m + h) →
      xs (F2.G m h j) (cf (m + h) T) = ∑ k ∈ T, F2.gen m h j k :=
    fun j T hT => (cf_facts T hT).1 (fun k => F2.gen m h j k)
  have hcf : ∀ T : Finset ℕ, (∀ k ∈ T, k < m + h) → xs x (cf (m + h) T) = ∑ k ∈ T, g k := by
    intro T hT
    rw [← (cf_facts T hT).1 g]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hU : xs x univ = ∑ k ∈ range (m + h), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (m + h)]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hK_lt : ∀ k ∈ F2.K m h, k < m + h := by
    intro k hk; simp only [F2.K, Finset.mem_Ico] at hk; omega
  have hQ_lt : ∀ k ∈ F2.Q m, k < m + h := by
    intro k hk; simp only [F2.Q, Finset.mem_Ico] at hk; omega
  have e0 : xs x (cf (m + h) {0}) = g 0 := by
    rw [hcf {0} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]; simp
  have e1 : xs x (cf (m + h) {1}) = g 1 := by
    rw [hcf {1} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]; simp
  have em : xs x (cf (m + h) {m}) = g m := by
    rw [hcf {m} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]; simp
  have em1 : xs x (cf (m + h) {m + 1}) = g (m + 1) := by
    rw [hcf {m + 1} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega)]; simp
  have eK : xs x (cf (m + h) (F2.K m h)) = ∑ k ∈ F2.K m h, g k := hcf _ hK_lt
  have eQ : xs x (cf (m + h) (F2.Q m)) = ∑ k ∈ F2.Q m, g k := hcf _ hQ_lt
  -- the partition of range (m+h)
  have hnK1 : m + 1 ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hnK0 : m ∉ F2.K m h := by simp only [F2.K, Finset.mem_Ico]; omega
  have hpart : ∑ k ∈ range (m + h), g k =
      g 0 + g 1 + ∑ k ∈ F2.Q m, g k + g m + g (m + 1) + ∑ k ∈ F2.K m h, g k := by
    have hdecomp : range (m + h) = insert 0 (insert 1 (F2.Q m ∪ insert m (insert (m + 1) (F2.K m h)))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, F2.Q, F2.K, Finset.mem_Ico]
      omega
    have d1 : Disjoint (F2.Q m) (insert m (insert (m + 1) (F2.K m h))) := by
      refine Finset.disjoint_left.2 ?_
      intro a ha hb
      simp only [F2.Q, F2.K, Finset.mem_Ico, Finset.mem_insert] at ha hb
      omega
    have n0 : (0 : ℕ) ∉ insert 1 (F2.Q m ∪ insert m (insert (m + 1) (F2.K m h))) := by
      simp only [Finset.mem_insert, Finset.mem_union, F2.Q, F2.K, Finset.mem_Ico]; omega
    have n1 : (1 : ℕ) ∉ F2.Q m ∪ insert m (insert (m + 1) (F2.K m h)) := by
      simp only [Finset.mem_insert, Finset.mem_union, F2.Q, F2.K, Finset.mem_Ico]; omega
    have nm : m ∉ insert (m + 1) (F2.K m h) := by
      simp only [Finset.mem_insert]
      rintro (hx | hx)
      · omega
      · exact hnK0 hx
    have nm1 : m + 1 ∉ F2.K m h := hnK1
    rw [hdecomp, Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_union d1,
      Finset.sum_insert nm, Finset.sum_insert nm1]
    ring
  have htot : g 0 + g 1 + ∑ k ∈ F2.Q m, g k + g m + g (m + 1) + ∑ k ∈ F2.K m h, g k =
      F2.D h * (m + 2 * h) := by
    rw [← hpart, ← hU, hxU]
  -- lower and upper bounds from Core
  have hlow : ∀ S : Finset (Fin (m + h)), ∀ c : ℝ, (∀ j, c ≤ xs (F2.G m h j) S) → c ≤ xs x S :=
    fun S c hS => ((hEB S c).1 hS).2 x hx
  have hup : ∀ S : Finset (Fin (m + h)), ∀ c : ℝ, (∀ j, xs (F2.G m h j) S ≤ c) → xs x S ≤ c :=
    fun S c hS => (hEB S c).2 hS x hx
  -- value bounds
  have h1u : g 1 ≤ F2.D h := by
    have := hup (cf (m + h) {1}) (F2.D h) (fun j => by
      rw [hGcf j {1} (by intro k hk; simp only [Finset.mem_singleton] at hk; omega),
        Finset.sum_singleton]
      exact F2_p2_ub m h hm hh j)
    rwa [e1] at this
  have h1 : F2.D h ≤ g 1 := by
    have := hxD ⟨1, by omega⟩
    rw [← hg ⟨1, by omega⟩] at this
    exact this
  have h0 : F2.D h ≤ g 0 := by
    have := hxD ⟨0, by omega⟩
    rw [← hg ⟨0, by omega⟩] at this
    exact this
  have hQlow : ((m : ℝ) - 2) * F2.D h ≤ ∑ k ∈ F2.Q m, g k := by
    have hcardQ : ((F2.Q m).card : ℝ) = (m : ℝ) - 2 := by
      simp only [F2.Q, Nat.card_Ico]
      rw [Nat.cast_sub (by omega)]; norm_num
    have hle : ∑ k ∈ F2.Q m, F2.D h ≤ ∑ k ∈ F2.Q m, g k := by
      apply Finset.sum_le_sum
      intro k hk
      have := hxD ⟨k, hQ_lt k hk⟩
      rw [← hg ⟨k, hQ_lt k hk⟩] at this
      exact this
    rw [Finset.sum_const, nsmul_eq_mul, hcardQ] at hle
    exact hle
  have ha : 2 * F2.D h * ((h : ℝ) - 1) ≤ g (m + 1) + ∑ k ∈ F2.K m h, g k := by
    have := hlow (cf (m + h) (insert (m + 1) (F2.K m h))) (2 * F2.D h * ((h : ℝ) - 1)) (fun j => by
      rw [hGcf j _ (by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · omega
        · exact hK_lt k hk)]
      exact (F2_Hminus_lb m h hm hh j).1)
    rw [hcf _ (by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · omega
      · exact hK_lt k hk), Finset.sum_insert hnK1] at this
    exact this
  have hb : 2 * F2.D h * ((h : ℝ) - 1) ≤ g m + ∑ k ∈ F2.K m h, g k := by
    have := hlow (cf (m + h) (insert m (F2.K m h))) (2 * F2.D h * ((h : ℝ) - 1)) (fun j => by
      rw [hGcf j _ (by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · omega
        · exact hK_lt k hk)]
      exact (F2_Hminus_lb m h hm hh j).2)
    rw [hcf _ (by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · omega
      · exact hK_lt k hk), Finset.sum_insert hnK0] at this
    exact this
  have h3 : ∀ κ ∈ F2.K m h, F2.D h * (2 * (h : ℝ) - 1) ≤ xs x (cf (m + h) (F2.third m h κ)) := by
    intro κ hκ
    apply hlow
    intro j
    have hT : ∀ k ∈ F2.third m h κ, k < m + h := by
      intro k hk
      unfold F2.third at hk
      simp only [Finset.mem_insert, Finset.mem_erase] at hk
      rcases hk with rfl | rfl | rfl | ⟨_, hk⟩
      · omega
      · omega
      · omega
      · exact hK_lt k hk
    rw [hGcf j _ hT]
    exact F2_third_lb m h hm hh κ hκ j
  have hthird := F2_third_sum m h hm hh x h3
  rw [e0, em, em1, eK] at hthird
  have halg := F2_alg (F2.rho h) (F2.D h) (m : ℝ) (h : ℝ) (g 0) (g 1) (∑ k ∈ F2.Q m, g k)
    (g m) (g (m + 1)) (∑ k ∈ F2.K m h, g k)
    (by unfold F2.rho; linarith) (by unfold F2.rho; ring) htot h0 h1 hQlow h1u
    (by linarith) (by linarith) hthird
  obtain ⟨hg0, hg1, hQeq⟩ := halg
  -- pin the Q-coordinates
  have hpin : ∀ i' ∈ cf (m + h) (F2.Q m), x i' = F2.D h := by
    apply sum_pin x (fun _ => F2.D h) (cf (m + h) (F2.Q m))
    · intro i' _; exact hxD i'
    · have hcardc := (cf_facts (F2.Q m) hQ_lt).2
      have hcardQ : ((F2.Q m).card : ℝ) = (m : ℝ) - 2 := by
        simp only [F2.Q, Nat.card_Ico]
        rw [Nat.cast_sub (by omega)]; norm_num
      change xs x (cf (m + h) (F2.Q m)) ≤ _
      rw [eQ, hQeq]
      simp only [Finset.sum_const, nsmul_eq_mul, hcardc, hcardQ]
      exact le_refl _
  by_cases hiQ : i.val ∈ F2.Q m
  · exact hpin i (by simp [cf, hiQ])
  · have hi01 : i.val = 0 ∨ i.val = 1 := by
      simp only [F2.Q, Finset.mem_Ico] at hiQ
      omega
    rcases hi01 with h0v | h1v
    · rw [← hg i, h0v]; linarith
    · rw [← hg i, h1v]; linarith

end ExactGames.Skel

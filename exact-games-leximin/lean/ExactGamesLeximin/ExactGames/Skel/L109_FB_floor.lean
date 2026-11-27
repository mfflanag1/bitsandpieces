import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L107_FB_core
import ExactGamesLeximin.ExactGames.Skel.L105_FB_total
import ExactGamesLeximin.ExactGames.Skel.L108_FB_rows
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L109: `FB_floor`

Group: famB. Uses: `FB_core` (L107_FB_core), `FB_total` (L105_FB_total), `FB_rows` (L108_FB_rows), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.6, Leximin (l. 1226–1230): every `x ∈ Core(v)` with `x ≥ 1_N` equals `φ`.

**Proof hint.** `envOf_bounds` + `cf_facts` + `FB_rows`: `x(cf (Icc 2 q)) ≤ q - 1` with `q - 1` terms `≥ 1` (`sum_pin`: `x = 1` there); `x₀ + x(cf ((Icc 1 q).erase 2)) ≤ q` with `q` terms (`x₀ = x₁ = 1`); `x₀ + x_f = q` and `x(Q) + x_g = 2q - 1` (both `≥` and total `3q - 1`), so `x_f = x_g = q - 1`. `funext`; cases on `i.val`. -/
theorem FB_floor (q : ℕ) (hq : 3 ≤ q) : ∀ x ∈ Core (FB.game q), (∀ i, 1 ≤ x i) → x = FB.psi q := by
  intro x hx hge
  obtain ⟨hR1, hR2, hR3, hR4, hR5, -⟩ := FB_rows q hq
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ : ∀ j, xs (FB.G q j) univ = 3 * (q : ℝ) - 1 := by
    intro j
    show ∑ i : Fin (q + 3), FB.gen q j i.val = _
    rw [Fin.sum_univ_eq_sum_range (fun k => FB.gen q j k) (q + 3)]
    exact FB_total q hq j
  have hLB : ∀ (S : Finset (Fin (q + 3))) (c : ℝ), (∀ j, c ≤ xs (FB.G q j) S) →
      ∀ y ∈ Core (FB.game q), c ≤ xs y S :=
    fun S c h => ((envOf_bounds (FB.G q) hτ S c).1 h).2
  have hUB : ∀ (S : Finset (Fin (q + 3))) (c : ℝ), (∀ j, xs (FB.G q j) S ≤ c) →
      ∀ y ∈ Core (FB.game q), xs y S ≤ c :=
    fun S c h => (envOf_bounds (FB.G q) hτ S c).2 h
  have hgame : FB.game q univ = 3 * (q : ℝ) - 1 := by
    obtain ⟨j, hj⟩ := (envOf_spec (FB.G q) univ).2
    rw [show FB.game q univ = envOf (FB.G q) univ from rfl, hj, hτ j]
  have hxuniv : xs x univ = 3 * (q : ℝ) - 1 := by rw [hx.1, hgame]
  obtain ⟨a, ha⟩ : ∃ a : Fin (q + 3), a.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (q + 3), f.val = q + 1 := ⟨⟨q + 1, by omega⟩, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin (q + 3), g.val = q + 2 := ⟨⟨q + 2, by omega⟩, rfl⟩
  have hcfm : ∀ i : Fin (q + 3), ∀ K : Finset ℕ, i ∈ cf (q + 3) K ↔ i.val ∈ K := by
    intro i K; simp [cf]
  have hfg : f ≠ g := fun e => by have := congrArg Fin.val e; rw [hf, hg] at this; omega
  have haf : a ≠ f := fun e => by have := congrArg Fin.val e; rw [ha, hf] at this; omega
  have hag : a ≠ g := fun e => by have := congrArg Fin.val e; rw [ha, hg] at this; omega
  have haQ : a ∉ cf (q + 3) (Icc 1 q) := by rw [hcfm]; simp [ha]
  have hfQ : f ∉ cf (q + 3) (Icc 1 q) := by rw [hcfm, hf]; simp
  have hgQ : g ∉ cf (q + 3) (Icc 1 q) := by rw [hcfm, hg]; simp
  have hsplit : ∀ y : Fin (q + 3) → ℝ,
      xs y univ = y a + xs y (cf (q + 3) (Icc 1 q)) + y f + y g := by
    intro y
    have hU : (insert a (insert f (insert g (cf (q + 3) (Icc 1 q)))) : Finset (Fin (q + 3))) = univ := by
      ext i
      simp only [Finset.mem_insert, hcfm, Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.ext_iff, ha, hf, hg]
      have := i.isLt
      omega
    unfold xs
    rw [← hU, Finset.sum_insert (by simp [haf, hag, haQ]), Finset.sum_insert (by simp [hfg, hfQ]),
      Finset.sum_insert hgQ]
    ring
  have hgenK : ∀ j (K : Finset ℕ), (∀ k ∈ K, k < q + 3) →
      xs (FB.G q j) (cf (q + 3) K) = ∑ k ∈ K, FB.gen q j k :=
    fun j K hK => (cf_facts (n := q + 3) K hK).1 (FB.gen q j)
  have hcardK : ∀ K : Finset ℕ, (∀ k ∈ K, k < q + 3) → (cf (q + 3) K).card = K.card :=
    fun K hK => (cf_facts (n := q + 3) K hK).2
  -- lower bounds
  have L1 : ∀ y ∈ Core (FB.game q), (q : ℝ) ≤ y a + y f := by
    intro y hy
    have := hLB {a, f} q (fun j => by
      show (q : ℝ) ≤ ∑ i ∈ ({a, f} : Finset (Fin (q + 3))), FB.gen q j i.val
      rw [Finset.sum_pair haf]
      show (q : ℝ) ≤ FB.gen q j a.val + FB.gen q j f.val
      rw [ha, hf]; linarith [hR1 j]) y hy
    unfold xs at this
    rwa [Finset.sum_pair haf] at this
  have L2 : ∀ y ∈ Core (FB.game q), 2 * (q : ℝ) - 1 ≤ y g + xs y (cf (q + 3) (Icc 1 q)) := by
    intro y hy
    have := hLB (insert g (cf (q + 3) (Icc 1 q))) (2 * (q : ℝ) - 1) (fun j => by
      show _ ≤ ∑ i ∈ insert g (cf (q + 3) (Icc 1 q)), FB.gen q j i.val
      rw [Finset.sum_insert hgQ]
      have := hgenK j (Icc 1 q) (fun k hk => by simp at hk; omega)
      change _ ≤ FB.gen q j g.val + xs (FB.G q j) (cf (q + 3) (Icc 1 q))
      rw [this, hg]; linarith [hR2 j]) y hy
    unfold xs at this ⊢
    rwa [Finset.sum_insert hgQ] at this
  have hE1 := L1 x hx
  have hE2 := L2 x hx
  have hs := hsplit x
  rw [hxuniv] at hs
  have hE1' : x a + x f = q := by linarith
  have hE2' : x g + xs x (cf (q + 3) (Icc 1 q)) = 2 * (q : ℝ) - 1 := by linarith
  -- pin 1: x = 1 on Icc 2 q
  have hP1 : ∀ i ∈ cf (q + 3) (Icc 2 q), x i = 1 := by
    have hub := hUB (cf (q + 3) (Icc 2 q)) ((q : ℝ) - 1) (fun j => by
      rw [hgenK j _ (fun k hk => by simp at hk; omega)]; exact hR3 j) x hx
    have hc : (cf (q + 3) (Icc 2 q)).card = q - 1 := by
      rw [hcardK _ (fun k hk => by simp at hk; omega), Nat.card_Icc]; omega
    have hle : ∑ i ∈ cf (q + 3) (Icc 2 q), x i ≤ ∑ i ∈ cf (q + 3) (Icc 2 q), (fun _ => (1 : ℝ)) i := by
      rw [Finset.sum_const, hc, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
      show xs x _ ≤ _
      push_cast; linarith
    exact sum_pin x (fun _ => (1 : ℝ)) _ (fun i _ => hge i) hle
  -- pin 2: x = 1 on {a} ∪ E
  have hP2 : ∀ i ∈ insert a (cf (q + 3) ((Icc 1 q).erase 2)), x i = 1 := by
    have hnot : a ∉ cf (q + 3) ((Icc 1 q).erase 2) := by rw [hcfm, ha]; simp
    have hub := hUB (insert a (cf (q + 3) ((Icc 1 q).erase 2))) (q : ℝ) (fun j => by
      show ∑ i ∈ insert a (cf (q + 3) ((Icc 1 q).erase 2)), FB.gen q j i.val ≤ _
      rw [Finset.sum_insert hnot]
      have := hgenK j ((Icc 1 q).erase 2) (fun k hk => by simp at hk; omega)
      change FB.gen q j a.val + xs (FB.G q j) (cf (q + 3) ((Icc 1 q).erase 2)) ≤ _
      rw [this, ha]; exact hR4 j) x hx
    have hc : (insert a (cf (q + 3) ((Icc 1 q).erase 2))).card = q := by
      rw [Finset.card_insert_of_notMem hnot, hcardK _ (fun k hk => by simp at hk; omega),
        Finset.card_erase_of_mem (by simp; omega), Nat.card_Icc]; omega
    have hle : ∑ i ∈ insert a (cf (q + 3) ((Icc 1 q).erase 2)), x i ≤
        ∑ i ∈ insert a (cf (q + 3) ((Icc 1 q).erase 2)), (fun _ => (1 : ℝ)) i := by
      rw [Finset.sum_const, hc, nsmul_eq_mul, mul_one]
      exact hub
    exact sum_pin x (fun _ => (1 : ℝ)) _ (fun i _ => hge i) hle
  have hxa : x a = 1 := hP2 a (Finset.mem_insert_self _ _)
  have hQ1 : ∀ i ∈ cf (q + 3) (Icc 1 q), x i = 1 := by
    intro i hi
    rw [hcfm, Finset.mem_Icc] at hi
    by_cases h2 : i.val = 2
    · exact hP1 i (by rw [hcfm, Finset.mem_Icc]; omega)
    · exact hP2 i (Finset.mem_insert_of_mem (by rw [hcfm, Finset.mem_erase, Finset.mem_Icc]; omega))
  have hcardQ : (cf (q + 3) (Icc 1 q)).card = q := by
    rw [hcardK _ (fun k hk => by simp at hk; omega), Nat.card_Icc]; omega
  have hSQ : xs x (cf (q + 3) (Icc 1 q)) = (q : ℝ) := by
    unfold xs
    rw [Finset.sum_congr rfl hQ1, Finset.sum_const, hcardQ, nsmul_eq_mul, mul_one]
  have hxf : x f = (q : ℝ) - 1 := by linarith
  have hxg : x g = (q : ℝ) - 1 := by linarith
  funext i
  show x i = FB.B0 q i.val
  have hi := i.isLt
  rcases (show i.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ q) ∨ i.val = q + 1 ∨ i.val = q + 2 by omega) with
    h | h | h | h
  · have : i = a := Fin.ext (by rw [ha]; exact h)
    rw [this, hxa]
    unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (norm_num; done) | (exfalso; simp_all; done)
  · rw [hQ1 i (by rw [hcfm, Finset.mem_Icc]; exact h)]
    unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (norm_num; done) | (exfalso; simp_all; done)
  · have : i = f := Fin.ext (by rw [hf]; exact h)
    rw [this, hxf, hf]
    unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (norm_num; done) | (exfalso; simp_all; done)
  · have : i = g := Fin.ext (by rw [hg]; exact h)
    rw [this, hxg, hg]
    unfold FB.B0; split_ifs <;> first | (exfalso; omega) | (norm_num; done) | (exfalso; simp_all; done)

end ExactGames.Skel

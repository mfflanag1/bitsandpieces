import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L100_FA_core
import ExactGamesLeximin.ExactGames.Skel.L98_FA_total
import ExactGamesLeximin.ExactGames.Skel.L101_FA_rows
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L102: `FA_floor`

Group: famA. Uses: `FA_core` (L100_FA_core), `FA_total` (L98_FA_total), `FA_rows` (L101_FA_rows), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.5, Leximin (l. 1189–1193): every `x ∈ Core(v)` with `x ≥ 1_N` equals `φ`.

**Proof hint.** From `envOf_bounds` and `FA_rows`: `x(P) + x_f = p + 2` and `x(Q) + x_g = q + 2` (both `≥`, total `p + q + 4`), `x_{y₁} + x_{x_i} ≤ 2` (so `x_{y₁} = 1`, `x = 1` on `P`), and `x(P) + x_g ≥ p + 2` (every row has `A(P) + A_g ≥ p + 2`), so `x_g ≥ x_f = 2`; then `x(Q) ≤ q` and `sum_pin` give `x = 1` on `Q`, `x_g = 2`. `funext`, cases on `i.val`. -/
theorem FA_floor (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∀ x ∈ Core (FA.game p q), (∀ i, 1 ≤ x i) → x = FA.psi p q := by
  intro x hx hge
  obtain ⟨hR1, hR2, hR3, hR4, _⟩ := FA_rows p q hp hq
  -- every generator has total p + q + 4, so envOf_bounds applies
  have hτ : ∀ j, xs (FA.G p q j) univ = (p : ℝ) + q + 4 := by
    intro j
    show ∑ i : Fin (p + q + 2), FA.gen p q j i.val = _
    rw [Fin.sum_univ_eq_sum_range (fun k => FA.gen p q j k) (p + q + 2)]
    exact FA_total p q hp hq j
  have hLB : ∀ (S : Finset (Fin (p + q + 2))) (c : ℝ), (∀ j, c ≤ xs (FA.G p q j) S) →
      ∀ y ∈ Core (FA.game p q), c ≤ xs y S :=
    fun S c h => ((envOf_bounds (FA.G p q) hτ S c).1 h).2
  have hUB : ∀ (S : Finset (Fin (p + q + 2))) (c : ℝ), (∀ j, xs (FA.G p q j) S ≤ c) →
      ∀ y ∈ Core (FA.game p q), xs y S ≤ c :=
    fun S c h => (envOf_bounds (FA.G p q) hτ S c).2 h
  have hgame : FA.game p q univ = (p : ℝ) + q + 4 := by
    obtain ⟨j, hj⟩ := (envOf_spec (FA.G p q) univ).2
    rw [show FA.game p q univ = envOf (FA.G p q) univ from rfl, hj, hτ j]
  have hxuniv : xs x univ = (p : ℝ) + q + 4 := by rw [hx.1, hgame]
  -- the four blocks: P = x-players, Q = y-players, f = p+q, g = p+q+1
  obtain ⟨f, hf⟩ : ∃ f : Fin (p + q + 2), f.val = p + q := ⟨⟨p + q, by omega⟩, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin (p + q + 2), g.val = p + q + 1 := ⟨⟨p + q + 1, by omega⟩, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y : Fin (p + q + 2), y.val = p := ⟨⟨p, by omega⟩, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin (p + q + 2)), P = cf (p + q + 2) (range p) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin (p + q + 2)), Q = cf (p + q + 2) (Ico p (p + q)) := ⟨_, rfl⟩
  have hmemP : ∀ i : Fin (p + q + 2), i ∈ P ↔ i.val < p := by
    intro i; rw [hP]; simp [cf]
  have hmemQ : ∀ i : Fin (p + q + 2), i ∈ Q ↔ p ≤ i.val ∧ i.val < p + q := by
    intro i; rw [hQ]; simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  have hfg : f ≠ g := fun e => by have := congrArg Fin.val e; rw [hf, hg] at this; omega
  have hfP : f ∉ P := fun h => by rw [hmemP] at h; rw [hf] at h; omega
  have hgP : g ∉ P := fun h => by rw [hmemP] at h; rw [hg] at h; omega
  have hgQ : g ∉ Q := fun h => by rw [hmemQ] at h; rw [hg] at h; omega
  have hPQdisj : Disjoint P Q := Finset.disjoint_left.mpr (fun i hiP hiQ => by
    rw [hmemP] at hiP; rw [hmemQ] at hiQ; omega)
  have hfgdisj : Disjoint (P ∪ Q) {f, g} := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_union, hmemP, hmemQ] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl
    · rw [hf] at hi; omega
    · rw [hg] at hi; omega
  have hPQ : P ∪ Q ∪ {f, g} = univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true, hmemP, hmemQ, Fin.ext_iff, hf, hg]
    have := i.isLt
    omega
  have hsplit : ∀ y : Fin (p + q + 2) → ℝ, xs y univ = xs y P + xs y Q + y f + y g := by
    intro y
    unfold xs
    rw [← hPQ, Finset.sum_union hfgdisj, Finset.sum_union hPQdisj, Finset.sum_pair hfg]
    ring
  -- sums of generators and of x over the blocks
  have hgenK : ∀ j (K : Finset ℕ), (∀ k ∈ K, k < p + q + 2) →
      xs (FA.G p q j) (cf (p + q + 2) K) = ∑ k ∈ K, FA.gen p q j k :=
    fun j K hK => (cf_facts (n := p + q + 2) K hK).1 (FA.gen p q j)
  have hGP : ∀ j, ∑ i ∈ P, FA.G p q j i = ∑ k ∈ range p, FA.gen p q j k := by
    intro j; rw [hP]; exact hgenK j _ (fun k hk => by simp at hk; omega)
  have hGQ : ∀ j, ∑ i ∈ Q, FA.G p q j i = ∑ k ∈ Ico p (p + q), FA.gen p q j k := by
    intro j; rw [hQ]; exact hgenK j _ (fun k hk => by simp at hk; omega)
  have hcardP : P.card = p := by
    rw [hP, (cf_facts (n := p + q + 2) (range p) (fun k hk => by simp at hk; omega)).2, Finset.card_range]
  have hcardQ : Q.card = q := by
    rw [hQ, (cf_facts (n := p + q + 2) (Ico p (p + q)) (fun k hk => by simp at hk; omega)).2,
      Nat.card_Ico]
    omega
  have hGinsF : ∀ j, xs (FA.G p q j) (insert f P) = FA.gen p q j (p + q) + ∑ k ∈ range p, FA.gen p q j k := by
    intro j
    show ∑ i ∈ insert f P, FA.G p q j i = _
    rw [Finset.sum_insert hfP, hGP j]
    show FA.gen p q j f.val + _ = _
    rw [hf]
  have hGinsG : ∀ j, xs (FA.G p q j) (insert g Q) = FA.gen p q j (p + q + 1) + ∑ k ∈ Ico p (p + q), FA.gen p q j k := by
    intro j
    show ∑ i ∈ insert g Q, FA.G p q j i = _
    rw [Finset.sum_insert hgQ, hGQ j]
    show FA.gen p q j g.val + _ = _
    rw [hg]
  have hGinsGP : ∀ j, xs (FA.G p q j) (insert g P) = FA.gen p q j (p + q + 1) + ∑ k ∈ range p, FA.gen p q j k := by
    intro j
    show ∑ i ∈ insert g P, FA.G p q j i = _
    rw [Finset.sum_insert hgP, hGP j]
    show FA.gen p q j g.val + _ = _
    rw [hg]
  -- Core lower bounds on the three coalitions
  have L1 : ∀ y ∈ Core (FA.game p q), (p : ℝ) + 2 ≤ xs y (insert f P) := fun y hy =>
    hLB _ _ (fun j => by rw [hGinsF j]; linarith [hR1 j]) y hy
  have L2 : ∀ y ∈ Core (FA.game p q), (q : ℝ) + 2 ≤ xs y (insert g Q) := fun y hy =>
    hLB _ _ (fun j => by rw [hGinsG j]; linarith [hR2 j]) y hy
  have L3 : ∀ y ∈ Core (FA.game p q), (p : ℝ) + 2 ≤ xs y (insert g P) := fun y hy =>
    hLB _ _ (fun j => by rw [hGinsGP j]; linarith [hR1 j, hR4 j]) y hy
  have hxins : ∀ y : Fin (p + q + 2) → ℝ, xs y (insert f P) = y f + xs y P :=
    fun y => Finset.sum_insert hfP
  have hxinsG : ∀ y : Fin (p + q + 2) → ℝ, xs y (insert g Q) = y g + xs y Q :=
    fun y => Finset.sum_insert hgQ
  have hxinsGP : ∀ y : Fin (p + q + 2) → ℝ, xs y (insert g P) = y g + xs y P :=
    fun y => Finset.sum_insert hgP
  -- x-side equalities: x(P) + x_f = p + 2 and x(Q) + x_g = q + 2
  have h1 := L1 x hx
  have h2 := L2 x hx
  have hs := hsplit x
  rw [hxins] at h1
  rw [hxinsG] at h2
  rw [hxuniv] at hs
  have hE1 : xs x P + x f = (p : ℝ) + 2 := by linarith
  have hE2 : xs x Q + x g = (q : ℝ) + 2 := by linarith
  -- pair bounds: x(y1) + x(i) ≤ 2 for i < p
  have hpair : ∀ i : Fin (p + q + 2), i.val < p → x y1 + x i ≤ 2 := by
    intro i hi
    have hne : y1 ≠ i := fun e => by
      have := congrArg Fin.val e
      rw [hy1] at this; omega
    have hU := (envOf_bounds (FA.G p q) hτ ({y1, i} : Finset (Fin (p + q + 2))) 2).2
      (fun j => by
        show ∑ k ∈ ({y1, i} : Finset (Fin (p + q + 2))), FA.G p q j k ≤ 2
        rw [Finset.sum_pair hne]
        show FA.gen p q j y1.val + FA.gen p q j i.val ≤ 2
        rw [hy1]; exact hR3 j i.val hi) x hx
    unfold xs at hU
    rw [Finset.sum_pair hne] at hU
    exact hU
  have hy1x : x y1 = 1 := by
    have h0 := hpair ⟨0, by omega⟩ (by show 0 < p; omega)
    linarith [hge ⟨0, by omega⟩, hge y1]
  have hP1 : ∀ i ∈ P, x i = 1 := by
    intro i hi
    have hpi := hpair i ((hmemP i).mp hi)
    exact le_antisymm (by linarith [hy1x]) (hge i)
  have hSP : xs x P = (p : ℝ) := by
    unfold xs
    rw [Finset.sum_congr rfl hP1, Finset.sum_const, hcardP, nsmul_eq_mul, mul_one]
  have hxf : x f = 2 := by linarith [hE1, hSP]
  have hxg_ge : 2 ≤ x g := by
    have h3 := L3 x hx
    rw [hxinsGP] at h3
    linarith [hSP]
  have hQ1 : ∀ i ∈ Q, x i = 1 := by
    have hle : ∑ i ∈ Q, x i ≤ ∑ i ∈ Q, (1 : ℝ) := by
      rw [Finset.sum_const, hcardQ, nsmul_eq_mul, mul_one]
      show xs x Q ≤ (q : ℝ)
      linarith [hE2, hxg_ge]
    intro i hi
    exact sum_pin x (fun _ => (1 : ℝ)) Q (fun i hi => hge i) hle i hi
  have hxg : x g = 2 := by
    have hSQ : xs x Q = (q : ℝ) := by
      unfold xs
      rw [Finset.sum_congr rfl hQ1, Finset.sum_const, hcardQ, nsmul_eq_mul, mul_one]
    linarith [hE2, hSQ]
  funext i
  show x i = FA.A0 p q i.val
  rcases (show i.val < p ∨ (p ≤ i.val ∧ i.val < p + q) ∨ i.val = p + q ∨ i.val = p + q + 1 by
    omega) with h1' | h1' | h1' | h1'
  · rw [hP1 i ((hmemP i).mpr h1')]
    unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  · rw [hQ1 i ((hmemQ i).mpr h1')]
    unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  · have hif : i = f := Fin.ext (by rw [hf]; exact h1')
    rw [hif, hxf, hf]
    unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  · have hig : i = g := Fin.ext (by rw [hg]; exact h1')
    rw [hig, hxg, hg]
    unfold FA.A0; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega

end ExactGames.Skel

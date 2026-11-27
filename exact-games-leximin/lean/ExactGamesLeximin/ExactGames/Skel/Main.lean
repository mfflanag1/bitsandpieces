import ExactGamesLeximin.ExactGames.Skel.AllLemmas
import ExactGamesLeximin.ExactGames.Skel.Sanity

/-!
# The main theorems, assembled from the lemma files

Every theorem is proved from the lemma files `L01_…`–`L111_…`. See `STATEMENTS.md` for the
map to the paper.

* Section 2: Lemma 2.3 from Theorem 2.2 (`LlerenaMauriLorenz`, a named hypothesis);
  Corollary 2.6 (both parts); Theorem 2.4 (except the single pair `(m, h) = (2, 3)`);
  Theorem 2.5 (complete).
* Sections 4–5: Lemma 4.1, Corollary 4.4, Lemma 5.1, Proposition 5.2, Lemma 5.3,
  Proposition 5.5 for `|H| = 2`.
* Section 6: Propositions 6.1–6.3 for all parameters.
* Section 7: Lemma 7.3, Propositions 7.4–7.6 for all parameters.
-/

namespace ExactGames.Skel.Main

open Finset ExactGames ExactGames.Skel

/-! ## Section 2 -/

/-- **Lemma 2.3**, first assertion, from Theorem 2.2 (Llerena–Mauri) as a hypothesis. -/
theorem lemma_2_3 (hLM : LlerenaMauriLorenz) {n : ℕ} {v : Finset (Fin n) → ℝ} (hv0 : v ∅ = 0)
    {x : Fin n → ℝ} (hx : x ∈ Core v) (hep : ExactPartition v x) : IsLmin v x :=
  lemma_ep hLM hv0 hx hep

/-- **Lemma 2.3**, second assertion: `v` is an exact partition game iff every cut of
`Lmin(v)` is tight. -/
theorem lemma_2_3_iff (hLM : LlerenaMauriLorenz) {n : ℕ} {v : Finset (Fin n) → ℝ}
    (hv0 : v ∅ = 0) {ψ : Fin n → ℝ} (hψ : IsLmin v ψ) : IsEPGame v ↔ ExactPartition v ψ :=
  ep_game_iff hLM hv0 hψ

/-- **Lemma 2.3**, consequence used in Corollary 2.6: a game whose `Lmin` has a slack cut is
not an exact partition game. -/
theorem not_ep_of_slack_cut (hLM : LlerenaMauriLorenz) {n : ℕ} {v : Finset (Fin n) → ℝ}
    (hv0 : v ∅ = 0) {ψ : Fin n → ℝ} (hψ : IsLmin v ψ) {L H : Finset (Fin n)}
    (hcut : IsCut ψ L H) (hs : v H < xs ψ H) : ¬ IsEPGame v := fun h =>
  not_exactPartition_of_slack hcut hs ((ep_game_iff hLM hv0 hψ).mp h)

/-- **Corollary 2.6**, five-player part: the games of Example 2.7 (`= Proposition 6.3` at
`(3, 2)`) and of Proposition 6.1 at `m = 4` are zero-normalized exact games that are not exact
partition games (given Theorem 2.2). -/
theorem cor_2_6_five (hLM : LlerenaMauriLorenz) :
    (IsExact ex27 ∧ ZeroNormalized ex27 ∧ ¬ IsEPGame ex27) ∧
      (IsExact fam1m4 ∧ ZeroNormalized fam1m4 ∧ ¬ IsEPGame fam1m4) := by
  have h1 : ex27 ∅ = ((0 : ℚ) : ℝ) := castGame_val (by decide +kernel)
  have h2 : fam1m4 ∅ = ((0 : ℚ) : ℝ) := castGame_val (by decide +kernel)
  rw [Rat.cast_zero] at h1 h2
  exact ⟨⟨ex27_exact, ex27_zero, not_ep_of_slack_cut hLM h1 ex27_lmin ex27_cut ex27_slack⟩,
    ⟨fam1m4_exact, fam1m4_zero, not_ep_of_slack_cut hLM h2 fam1m4_lmin fam1m4_cut fam1m4_slack⟩⟩

/-- **Corollary 2.6**, small games: with at most four players, every cut of `Lmin(v)` is tight
(so `v` is an exact partition game, witnessed by `Lmin(v)`). -/
theorem cor_2_6_small {n : ℕ} (hn : n ≤ 4) {v : Finset (Fin n) → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) {ψ : Fin n → ℝ} (hψ : IsLmin v ψ) : ExactPartition v ψ := by
  intro L H hcut
  by_contra hnt
  have hs : v H < xs ψ H := lt_of_le_of_ne (hψ.1.2 H) (fun h => hnt h.symm)
  have hcard : L.card + H.card = n := by
    rw [hcut.2.2.1, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ L
    simp only [Fintype.card_fin] at this
    omega
  have h2 := cor_m1 hv hψ hcut hs
  have hH1 : 1 ≤ H.card := Finset.card_pos.mpr hcut.2.1
  rcases Nat.lt_or_ge H.card 2 with hH | hH
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (by omega : H.card = 1)
    have := prop_h1 hv hz hψ hcut
    omega
  · exact prop_m2_h2 hv hψ hcut hs (by omega) (by omega)

/-- **Corollary 2.6**, small games, with Theorem 2.2: `Lmin(v)` Lorenz-dominates every other
core allocation. -/
theorem cor_2_6_small_lorenz (hLM : LlerenaMauriLorenz) {n : ℕ} (hn : n ≤ 4)
    {v : Finset (Fin n) → ℝ} (hv : IsExact v) (hz : ZeroNormalized v) (hv0 : v ∅ = 0)
    {ψ : Fin n → ℝ} (hψ : IsLmin v ψ) : IsEPGame v ∧ ∀ y ∈ Core v, y ≠ ψ → LorenzDominates ψ y :=
  ⟨⟨ψ, hψ.1, cor_2_6_small hn hv hz hψ⟩,
    fun y hy hne => hLM n v ψ hv0 hψ.1 (cor_2_6_small hn hv hz hψ) y hy hne⟩

/-! ## Sections 4 and 5 -/

/-- **Lemma 4.1** (no improving direction below a cut). -/
theorem lemma_4_1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ d : Fin n → ℝ} (hφ : IsLmin v φ)
    {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hd : InTangent v φ d)
    (hL : ∀ i ∈ L, 0 ≤ d i) : ∀ i ∈ L, d i = 0 :=
  no_improve hφ hcut hd hL

/-- **Corollary 4.4**: a slack cut of `Lmin(v)` has `|L| ≥ 2`. -/
theorem cor_4_4 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hφ : IsLmin v φ) {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hs : v H < xs φ H) :
    2 ≤ L.card :=
  cor_m1 hv hφ hcut hs

/-- **Lemma 5.1** (sacrifice budget). -/
theorem lemma_5_1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : φ ∈ Core v) {L : Finset (Fin n)} {r : Fin n} (hr : r ∉ L)
    (hN : insert r L = univ) {ι : Type} [Fintype ι] (Q : ι → Finset (Fin n)) (lam : ι → ℝ)
    (hQ : ∀ i, Q i ⊆ L) (hT : ∀ i, Tight v φ (insert r (Q i))) (hlam : ∀ i, 0 ≤ lam i)
    (hc : ∀ j ∈ L, load Q lam j ≤ 1) :
    φ r * (∑ i, lam i - 1) ≤ ∑ j ∈ L, (1 - load Q lam j) * φ j :=
  sacrifice_budget hv hz hφ hr hN Q lam hQ hT hlam hc

/-- **Proposition 5.2**: a cut `(L, {r})` of `Lmin(v)` has `|L| ≥ 4`. -/
theorem prop_5_2 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hφ : IsLmin v φ) {L : Finset (Fin n)} {r : Fin n}
    (hcut : IsCut φ L {r}) : 4 ≤ L.card :=
  prop_h1 hv hz hφ hcut

/-- **Lemma 5.3** (overload). -/
theorem lemma_5_3 {n : ℕ} {v : Finset (Fin n) → ℝ} {x : Fin n → ℝ} (hv : IsExact v)
    (hz : ZeroNormalized v) (hx : x ∈ Core v) {H : Finset (Fin n)} {d : Fin n} (hd : d ∈ H)
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin n)) (lam : ι → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (hT : ∀ k, Tight v x (T k)) (hd2 : load T lam d = 2)
    (hH : ∀ i ∈ H, i ≠ d → load T lam i = 1)
    (hc : ∀ i ∉ H, 0 ≤ load T lam i ∧ load T lam i ≤ 1) :
    x d ≤ ∑ i ∈ Hᶜ, (1 - load T lam i) * x i :=
  overload hv hz hx hd T lam hlam hT hd2 hH hc

/-- **Proposition 5.5** for `|H| = 2`: a slack cut with `|L| = 2` does not have `|H| = 2`. -/
theorem prop_5_5_h2 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hv : IsExact v)
    (hφ : IsLmin v φ) {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hs : v H < xs φ H)
    (hL : L.card = 2) : H.card ≠ 2 :=
  fun hH => prop_m2_h2 hv hφ hcut hs hL hH

/-! ## Section 6: the realizing families for all parameters -/

/-- **Proposition 6.1** for every `m ≥ 4`. -/
theorem prop_6_1 (m : ℕ) (hm : 4 ≤ m) :
    IsExact (F1.game m) ∧ ZeroNormalized (F1.game m) ∧ IntegerValued (F1.game m) ∧
      ¬ Decomposable (F1.game m) ∧ IsLmin (F1.game m) (F1.psi m) ∧
      IsCut (F1.psi m) (cf (m + 1) (range m)) (cf (m + 1) {m}) ∧
      F1.game m (cf (m + 1) {m}) < xs (F1.psi m) (cf (m + 1) {m}) := by
  obtain ⟨-, hex, hz, hint⟩ := F1_core m hm
  exact ⟨hex, hz, hint, F1_indec m hm, F1_lmin m hm, (F1_cut m hm).1, (F1_cut m hm).2⟩

/-- **Proposition 6.2** for every `m ≥ 2`, `h ≥ 4`: `Lmin(v) = D 1_P + 2D 1_H` and
`v(H) = 2D(h-1) < 2Dh`, `D = (h-2)(h-3)`. -/
theorem prop_6_2 (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) :
    IsExact (F2.game m h) ∧ ZeroNormalized (F2.game m h) ∧ IntegerValued (F2.game m h) ∧
      ¬ Decomposable (F2.game m h) ∧ IsLmin (F2.game m h) (F2.psi m h) ∧
      IsCut (F2.psi m h) (cf (m + h) (F2.P m)) (cf (m + h) (F2.H m h)) ∧
      F2.game m h (cf (m + h) (F2.H m h)) = 2 * F2.D h * ((h : ℝ) - 1) ∧
      2 * F2.D h * ((h : ℝ) - 1) < xs (F2.psi m h) (cf (m + h) (F2.H m h)) ∧
      xs (F2.psi m h) (cf (m + h) (F2.H m h)) = 2 * F2.D h * h := by
  obtain ⟨-, hex, hz, hint⟩ := F2_core m h hm hh
  obtain ⟨hcut, hvH, hxH, hD⟩ := F2_cut m h hm hh
  refine ⟨hex, hz, hint, F2_indec m h hm hh, F2_lmin m h hm hh, hcut, hvH, ?_, hxH⟩
  rw [hxH]
  nlinarith

/-- **Proposition 6.3** for every `m ≥ 3`, `h ≥ 2`: `v(H) = 3h - 1 < 3h`. -/
theorem prop_6_3 (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    IsExact (F3.game m h) ∧ ZeroNormalized (F3.game m h) ∧ IntegerValued (F3.game m h) ∧
      ¬ Decomposable (F3.game m h) ∧ IsLmin (F3.game m h) (F3.psi m h) ∧
      IsCut (F3.psi m h) (cf (m + h) (range m)) (cf (m + h) (F3.H m h)) ∧
      F3.game m h (cf (m + h) (F3.H m h)) = 3 * (h : ℝ) - 1 ∧
      xs (F3.psi m h) (cf (m + h) (F3.H m h)) = 3 * h := by
  obtain ⟨-, hex, hz, hint⟩ := F3_core m h hm hh
  obtain ⟨hcut, hvH, hxH⟩ := F3_cut m h hm hh
  exact ⟨hex, hz, hint, F3_indec m h hm hh, F3_lmin m h hm hh, hcut, hvH, hxH⟩

theorem realized_6_1 (m : ℕ) (hm : 4 ≤ m) : SlackCutRealized m 1 := by
  obtain ⟨hex, hz, hint, hind, hl, hcut, hs⟩ := prop_6_1 m hm
  refine ⟨m + 1, F1.game m, F1.psi m, cf (m + 1) (range m), cf (m + 1) {m}, hex, hz, hint,
    hind, hl, hcut, ?_, ?_, hs⟩
  · rw [(cf_facts (n := m + 1) (range m) (fun k hk => by simp at hk; omega)).2, card_range]
  · rw [(cf_facts (n := m + 1) {m} (fun k hk => by simp at hk; omega)).2, card_singleton]

theorem realized_6_2 (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) : SlackCutRealized m h := by
  obtain ⟨hex, hz, hint, hind, hl, hcut, hvH, hlt, -⟩ := prop_6_2 m h hm hh
  refine ⟨m + h, F2.game m h, F2.psi m h, cf (m + h) (F2.P m), cf (m + h) (F2.H m h), hex, hz,
    hint, hind, hl, hcut, ?_, ?_, by rw [hvH]; exact hlt⟩
  · rw [(cf_facts (n := m + h) (F2.P m) (fun k hk => by simp [F2.P] at hk; omega)).2]
    simp [F2.P]
  · rw [(cf_facts (n := m + h) (F2.H m h) (fun k hk => by simp [F2.H] at hk; omega)).2]
    simp [F2.H]

theorem realized_6_3 (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) : SlackCutRealized m h := by
  obtain ⟨hex, hz, hint, hind, hl, hcut, hvH, hxH⟩ := prop_6_3 m h hm hh
  refine ⟨m + h, F3.game m h, F3.psi m h, cf (m + h) (range m), cf (m + h) (F3.H m h), hex, hz,
    hint, hind, hl, hcut, ?_, ?_, by rw [hvH, hxH]; linarith⟩
  · rw [(cf_facts (n := m + h) (range m) (fun k hk => by simp at hk; omega)).2, card_range]
  · rw [(cf_facts (n := m + h) (F3.H m h) (fun k hk => by simp [F3.H] at hk; omega)).2]
    simp [F3.H]

/-! ## Theorem 2.4 (size classification) -/

lemma mmin_of_ge4 {h : ℕ} (h4 : 4 ≤ h) : mmin h = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩
  rfl

/-- **Theorem 2.4**, "if" direction, for every pair `(m, h)` with `m ≥ m_min(h)`, with an
integer-valued indecomposable game. -/
theorem theorem_2_4_if (m h : ℕ) (hh : 1 ≤ h) (hm : mmin h ≤ m) : SlackCutRealized m h := by
  rcases Nat.lt_or_ge h 4 with h4 | h4
  · interval_cases h
    · exact realized_6_1 m hm
    · exact realized_6_3 m 2 hm le_rfl
    · exact realized_6_3 m 3 hm (by norm_num)
  · rw [mmin_of_ge4 h4] at hm
    exact realized_6_2 m h hm h4

/-- **Theorem 2.4**, "only if" direction, for every pair except `(m, h) = (2, 3)`. -/
theorem theorem_2_4_only_if (m h : ℕ) (hS : SlackCutRealized m h) (hex : ¬ (m = 2 ∧ h = 3)) :
    mmin h ≤ m := by
  obtain ⟨n, v, ψ, L, H, hv, hz, -, -, hψ, hcut, hL, hH, hs⟩ := hS
  have h2 : 2 ≤ m := hL ▸ cor_m1 hv hψ hcut hs
  have h1 : 1 ≤ h := hH ▸ Finset.card_pos.mpr hcut.2.1
  have k1 : h = 1 → 4 ≤ m := by
    intro e
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (hH.trans e)
    exact hL ▸ prop_h1 hv hz hψ hcut
  have k2 : ¬ (m = 2 ∧ h = 2) := fun ⟨a, b⟩ => prop_m2_h2 hv hψ hcut hs (hL.trans a) (hH.trans b)
  rcases Nat.lt_or_ge h 4 with h4 | h4
  · interval_cases h
    · exact k1 rfl
    · show 3 ≤ m; omega
    · show 3 ≤ m; omega
  · rw [mmin_of_ge4 h4]; exact h2

/-- **Theorem 2.4** as an equivalence, for every `h ≥ 1` and every pair except `(2, 3)`. -/
theorem theorem_2_4 (m h : ℕ) (hh : 1 ≤ h) (hex : ¬ (m = 2 ∧ h = 3)) :
    SlackCutRealized m h ↔ mmin h ≤ m :=
  ⟨fun hS => theorem_2_4_only_if m h hS hex, theorem_2_4_if m h hh⟩

/-! ## Section 7 -/

/-- **Lemma 7.3** (i)–(iv). -/
theorem lemma_7_3 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)}
    {f g : Fin n} (hs : SplitHyp v φ L P Q f g) :
    (∀ d, InDL v φ P Q f g d → (∀ i ∈ L, 0 ≤ d i) → ∀ i ∈ L, d i = 0) ∧
    (∀ A, A ⊆ L → A.Nonempty → ∃ T, T ≠ univ ∧ Tight v φ T ∧
      (T ∩ A).card < (if f ∈ T then (P ∩ A).card else 0) + (if g ∈ T then (Q ∩ A).card else 0)) ∧
    (∃ d : Fin n → ℝ, InDL v φ P Q f g d ∧ ∑ i ∈ P, d i = φ f) ∧ 0 < φ f ∧
    (∀ T, Tight v φ T → f ∈ T → g ∈ T → Disjoint T P → 2 ≤ (Q \ T).card) :=
  ⟨fun _ hd hnn => improve_i hs hd hnn, fun _ hA hAne => improve_ii hs hA hAne, improve_iii hs,
    (split_basic hs).2.2.2.2.1, fun _ hT hf hg hP => improve_iv hs hT hf hg hP⟩

/-- **Proposition 7.4**: if `p = 1` then `q ≥ 3`, and if `q = 1` then `p ≥ 3`. -/
theorem prop_7_4 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)}
    {f g : Fin n} (hs : SplitHyp v φ L P Q f g) :
    (P.card = 1 → 3 ≤ Q.card) ∧ (Q.card = 1 → 3 ≤ P.card) :=
  ⟨prop_g1 hs, prop_g1 (splitHyp_swap hs)⟩

/-- **Proposition 7.5** for all `p, q ≥ 2`. -/
theorem prop_7_5 (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsExact (FA.game p q) ∧ ZeroNormalized (FA.game p q) ∧ IntegerValued (FA.game p q) ∧
      IsLmin (FA.game p q) (FA.psi p q) ∧
      IsCut (FA.psi p q) (cf (p + q + 2) (range (p + q))) {⟨p + q, by omega⟩, ⟨p + q + 1, by omega⟩} ∧
      FA.game p q {⟨p + q, by omega⟩, ⟨p + q + 1, by omega⟩} = 0 ∧
      Tight (FA.game p q) (FA.psi p q) (insert ⟨p + q, by omega⟩ (cf (p + q + 2) (range p))) ∧
      Tight (FA.game p q) (FA.psi p q)
        (insert ⟨p + q + 1, by omega⟩ (cf (p + q + 2) (Ico p (p + q)))) := by
  obtain ⟨-, hex, hz, hint⟩ := FA_core p q hp hq
  obtain ⟨hcut, hv, -, ht1, ht2⟩ := FA_split p q hp hq
  exact ⟨hex, hz, hint, FA_lmin p q hp hq, hcut, hv, ht1, ht2⟩

/-- **Proposition 7.6** for all `q ≥ 3`: `v({f, g}) = q < 2q - 2`. -/
theorem prop_7_6 (q : ℕ) (hq : 3 ≤ q) :
    IsExact (FB.game q) ∧ ZeroNormalized (FB.game q) ∧ IntegerValued (FB.game q) ∧
      IsLmin (FB.game q) (FB.psi q) ∧
      IsCut (FB.psi q) (cf (q + 3) (range (q + 1))) {⟨q + 1, by omega⟩, ⟨q + 2, by omega⟩} ∧
      FB.game q {⟨q + 1, by omega⟩, ⟨q + 2, by omega⟩} = q ∧ (q : ℝ) < 2 * q - 2 ∧
      Tight (FB.game q) (FB.psi q) (insert ⟨q + 1, by omega⟩ (cf (q + 3) {0})) ∧
      Tight (FB.game q) (FB.psi q) (insert ⟨q + 2, by omega⟩ (cf (q + 3) (Icc 1 q))) := by
  obtain ⟨-, hex, hz, hint⟩ := FB_core q hq
  obtain ⟨hcut, hv, -, ht1, ht2⟩ := FB_split q hq
  have : (3 : ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨hex, hz, hint, FB_lmin q hq, hcut, hv, by linarith, ht1, ht2⟩

theorem split_realized_A (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) : TightSplitRealized p q := by
  obtain ⟨hex, hz, hint, hl, hcut, hv, ht1, ht2⟩ := prop_7_5 p q hp hq
  have hx := (FA_split p q hp hq).2.2.1
  have hcf := cf_set_facts (n := p + q + 2) (range p) (Ico p (p + q))
  refine ⟨p + q + 2, FA.game p q, FA.psi p q, cf (p + q + 2) (range (p + q)),
    cf (p + q + 2) (range p), cf (p + q + 2) (Ico p (p + q)), ⟨p + q, by omega⟩,
    ⟨p + q + 1, by omega⟩, hex, hz, hint, hl, by simp [Fin.ext_iff], hcut,
    by rw [hv, hx]; norm_num, ?_, ?_, ?_, ?_, ht1, ht2⟩
  · apply hcf.2.2.2.1
    rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; omega
  · rw [← hcf.2.2.1]; congr 1; ext k; simp; omega
  · rw [(cf_facts (n := p + q + 2) (range p) (fun k hk => by simp at hk; omega)).2, card_range]
  · rw [(cf_facts (n := p + q + 2) (Ico p (p + q)) (fun k hk => by simp at hk; omega)).2]
    simp

theorem split_realized_B (q : ℕ) (hq : 3 ≤ q) : TightSplitRealized 1 q := by
  obtain ⟨hex, hz, hint, hl, hcut, hv, hlt, ht1, ht2⟩ := prop_7_6 q hq
  have hx := (FB_split q hq).2.2.1
  have hcf := cf_set_facts (n := q + 3) {0} (Icc 1 q)
  refine ⟨q + 3, FB.game q, FB.psi q, cf (q + 3) (range (q + 1)), cf (q + 3) {0},
    cf (q + 3) (Icc 1 q), ⟨q + 1, by omega⟩, ⟨q + 2, by omega⟩, hex, hz, hint, hl,
    by simp [Fin.ext_iff], hcut, by rw [hv, hx]; exact hlt, ?_, ?_, ?_, ?_, ht1, ht2⟩
  · apply hcf.2.2.2.1
    rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; omega
  · rw [← hcf.2.2.1]; congr 1; ext k; simp; omega
  · rw [(cf_facts (n := q + 3) {0} (fun k hk => by simp at hk; omega)).2, card_singleton]
  · rw [(cf_facts (n := q + 3) (Icc 1 q) (fun k hk => by simp at hk; omega)).2]
    simp

theorem split_realized_B' (p : ℕ) (hp : 3 ≤ p) : TightSplitRealized p 1 := by
  obtain ⟨n, v, ψ, L, P, Q, f, g, hv, hz, hint, hl, hfg, hcut, hsl, hd, hu, hpc, hqc, h1, h2⟩ :=
    split_realized_B p hp
  refine ⟨n, v, ψ, L, Q, P, g, f, hv, hz, hint, hl, hfg.symm, ?_, ?_, hd.symm,
    by rw [Finset.union_comm]; exact hu, hqc, hpc, h2, h1⟩
  · rw [Finset.pair_comm]; exact hcut
  · rw [Finset.pair_comm]; exact hsl

/-- **Theorem 2.5**, necessity (Propositions 7.1 and 7.4). -/
theorem theorem_2_5_only_if (p q : ℕ) (h : TightSplitRealized p q) :
    1 ≤ p ∧ 1 ≤ q ∧ 4 ≤ p + q := by
  obtain ⟨n, v, ψ, L, P, Q, f, g, hv, hz, -, hψ, hfg, hcut, hsl, hd, hu, hp, hq, h1, h2⟩ := h
  have hs : SplitHyp v ψ L P Q f g := ⟨hv, hz, hψ, hfg, hcut, hsl, hd, hu, h1, h2⟩
  obtain ⟨hp1, hq1⟩ := split_pq1 hs
  have a := prop_g1 hs
  have b := prop_g1 (splitHyp_swap hs)
  subst hp hq
  omega

/-- **Theorem 2.5** (two richer players): a slack cut with two richer players and a tight split
of type `(p, q)` exists iff `p ≥ 1`, `q ≥ 1`, `p + q ≥ 4`. -/
theorem theorem_2_5 (p q : ℕ) : TightSplitRealized p q ↔ 1 ≤ p ∧ 1 ≤ q ∧ 4 ≤ p + q := by
  refine ⟨theorem_2_5_only_if p q, fun ⟨hp, hq, hpq⟩ => ?_⟩
  rcases Nat.lt_or_ge p 2 with hp2 | hp2
  · obtain rfl : p = 1 := by omega
    exact split_realized_B q (by omega)
  · rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · obtain rfl : q = 1 := by omega
      exact split_realized_B' p (by omega)
    · exact split_realized_A p q hp2 hq2

end ExactGames.Skel.Main

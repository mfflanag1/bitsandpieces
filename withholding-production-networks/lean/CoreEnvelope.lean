/-
Withholding / destruction-proofness, Proposition "Monotone envelope of a core selection"
(floor:prop), part (b) and its consequence.

Pools `j = 0, ..., g-1`, each with two owners `(j,0) = h_j` and `(j,1) = l_j`; each owner
supplies its own resource; `F(C) = min_j (C_{h_j} + C_{l_j})`.  For every rule `q` that selects
an efficient core allocation at every profile, and every rule `y` that dominates `q` and is
destruction-proof for single owners, some profile `Π_j` (production 2) has
`y_N(Π_j) ≥ (g+3)/4 · F(C) = (n+6)/8 · F(C)` with `n = 2g` owners.

Reports are scalars (the single-resource domain).  The hypotheses on `q` and `y` are used only
at single-resource profiles, so the statement applies to the restriction of any rule on the
unbounded domain (Observation "Domains").
-/
import Mathlib

namespace Withholding.CoreEnvelope

open Finset

variable {g : ℕ}

/-- Owner `(j, s)`: pool `j`, side `s` (`0` = `h`, `1` = `l`). -/
abbrev Ow (g : ℕ) := Fin g × Fin 2

/-- A profile: each owner's report of its own resource. -/
abbrev Prof (g : ℕ) := Ow g → ℝ

/-- Worth of coalition `S` at profile `b`: `min_j` of the pool-`j` capacity held by `S`. -/
noncomputable def worth (hg : 0 < g) (b : Prof g) (S : Finset (Ow g)) : ℝ :=
  (univ : Finset (Fin g)).inf' ⟨⟨0, hg⟩, mem_univ _⟩
    (fun j => (if (j, 0) ∈ S then b (j, 0) else 0) + (if (j, 1) ∈ S then b (j, 1) else 0))

/-- `q` selects an efficient core allocation at every nonnegative profile. -/
def IsCoreSelection (hg : 0 < g) (q : Prof g → Ow g → ℝ) : Prop :=
  ∀ b : Prof g, (∀ i, 0 ≤ b i) →
    (∑ i, q b i = worth hg b univ) ∧ ∀ S : Finset (Ow g), worth hg b S ≤ ∑ i ∈ S, q b i

/-- Destruction-proofness for single owners: lowering one's own report does not raise one's
own payment. -/
def SingleDP (y : Prof g → Ow g → ℝ) : Prop :=
  ∀ (b : Prof g) (i : Ow g) (a : ℝ), (∀ k, 0 ≤ b k) → 0 ≤ a → a ≤ b i →
    y (Function.update b i a) i ≤ y b i

/-- `Π_j`: pool `j` has capacities `(1,1)`, every other pool `(4,1)`. -/
def Pi1 (j : Fin g) : Prof g := fun o => if o.2 = 1 then 1 else if o.1 = j then 1 else 4

/-- `Π_{ij}`: pools `i` and `j` have capacities `(1,1)`, the others `(4,1)`. -/
def Pi2 (i j : Fin g) : Prof g :=
  fun o => if o.2 = 1 then 1 else if o.1 = i ∨ o.1 = j then 1 else 4

lemma Pi1_nonneg (j : Fin g) : ∀ o, 0 ≤ Pi1 j o := by
  intro o; unfold Pi1; split_ifs <;> norm_num

lemma Pi2_nonneg (i j : Fin g) : ∀ o, 0 ≤ Pi2 i j o := by
  intro o; unfold Pi2; split_ifs <;> norm_num

lemma Pi2_comm (i j : Fin g) : Pi2 i j = Pi2 j i := by
  funext o; unfold Pi2; simp [or_comm]

/-- `Π_{ij}` is obtained from `Π_j` by owner `h_i` alone lowering its report from 4 to 1. -/
lemma Pi2_update {i j : Fin g} (hij : i ≠ j) : Pi2 i j = Function.update (Pi1 j) (i, 0) 1 := by
  funext o
  rcases o with ⟨p, s⟩
  by_cases h : (p, s) = (i, 0)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Pi2]
  · rw [Function.update_of_ne h]
    simp only [Pi2, Pi1]
    by_cases hs : s = 1
    · simp [hs]
    · have hp : p ≠ i := fun hp => h (by
        have : s = 0 := by omega
        rw [hp, this])
      simp [hs, hp]

lemma worth_le (hg : 0 < g) (b : Prof g) (S : Finset (Ow g)) (j : Fin g) :
    worth hg b S ≤
      (if (j, 0) ∈ S then b (j, 0) else 0) + (if (j, 1) ∈ S then b (j, 1) else 0) :=
  inf'_le _ (mem_univ j)

lemma le_worth (hg : 0 < g) (b : Prof g) (S : Finset (Ow g)) (c : ℝ)
    (h : ∀ j, c ≤ (if (j, 0) ∈ S then b (j, 0) else 0) + (if (j, 1) ∈ S then b (j, 1) else 0)) :
    c ≤ worth hg b S :=
  le_inf' _ _ fun j _ => h j

section core

variable (hg : 2 ≤ g) {q : Prof g → Ow g → ℝ}

include hg

lemma hg0 : 0 < g := by omega

/-- In a core selection, payments are nonnegative (singletons have worth 0 when `g ≥ 2`). -/
lemma q_nonneg (hq : IsCoreSelection (hg0 hg) q) (b : Prof g) (hb : ∀ i, 0 ≤ b i)
    (o : Ow g) : 0 ≤ q b o := by
  have h := (hq b hb).2 {o}
  rw [sum_singleton] at h
  refine le_trans ?_ h
  apply le_worth
  intro j
  have := hb (j, 0); have := hb (j, 1)
  split_ifs <;> linarith

/-- At `Π_j` both owners of pool `j` receive at least `1`. -/
lemma core_Pi1 (hq : IsCoreSelection (hg0 hg) q) (j : Fin g) :
    1 ≤ q (Pi1 j) (j, 0) ∧ 1 ≤ q (Pi1 j) (j, 1) := by
  set b := Pi1 j
  have hb := Pi1_nonneg j
  obtain ⟨heff, hcov⟩ := hq b hb
  have hnn := q_nonneg hg hq b hb
  -- the large-pool owners `l`
  set L : Finset (Ow g) := univ.filter (fun o => o.2 = 1 ∧ o.1 ≠ j)
  -- worth of the grand coalition is 2
  have hN : worth (hg0 hg) b univ ≤ 2 := by
    refine (worth_le _ b univ j).trans (le_of_eq ?_)
    simp [b, Pi1]; norm_num
  -- coalition `Lᶜ` has worth 2, so `q(L) ≤ 0`
  have hL : ∑ o ∈ L, q b o ≤ 0 := by
    have h1 := hcov Lᶜ
    have h2 : 2 ≤ worth (hg0 hg) b Lᶜ := by
      apply le_worth
      intro p
      by_cases hp : p = j
      · subst hp; simp [L, b, Pi1]; norm_num
      · simp [L, b, Pi1, hp] <;> norm_num
    have := sum_add_sum_compl L (q b)
    linarith
  have hside : ∀ s : Fin 2, 1 ≤ q b (j, s) := by
    intro s
    have h1 := hcov (insert (j, s) L)
    have hnot : (j, s) ∉ L := by simp [L]
    rw [sum_insert hnot] at h1
    have h2 : 1 ≤ worth (hg0 hg) b (insert (j, s) L) := by
      apply le_worth
      intro p
      by_cases hp : p = j
      · subst hp
        fin_cases s <;> simp [L, b, Pi1]
      · simp [L, b, Pi1, hp]
    linarith
  exact ⟨hside 0, hside 1⟩

/-- At `Π_{ij}` (`i ≠ j`) the two owners `h_i`, `h_j` together receive at least `1`. -/
lemma core_Pi2 (hq : IsCoreSelection (hg0 hg) q) {i j : Fin g} (hij : i ≠ j) :
    1 ≤ q (Pi2 i j) (i, 0) + q (Pi2 i j) (j, 0) := by
  set b := Pi2 i j
  have hb := Pi2_nonneg i j
  obtain ⟨heff, hcov⟩ := hq b hb
  set L : Finset (Ow g) := univ.filter (fun o => o.2 = 1 ∧ o.1 ≠ i ∧ o.1 ≠ j)
  have hN : worth (hg0 hg) b univ ≤ 2 := by
    refine (worth_le _ b univ j).trans (le_of_eq ?_)
    simp [b, Pi2]; norm_num
  have hL : ∑ o ∈ L, q b o ≤ 0 := by
    have h1 := hcov Lᶜ
    have h2 : 2 ≤ worth (hg0 hg) b Lᶜ := by
      apply le_worth
      intro p
      by_cases hpi : p = i
      · subst hpi; simp [L, b, Pi2] <;> norm_num
      · by_cases hpj : p = j
        · subst hpj; simp [L, b, Pi2] <;> norm_num
        · simp [L, b, Pi2, hpi, hpj] <;> norm_num
    have := sum_add_sum_compl L (q b)
    linarith
  have h1 := hcov (insert (i, 0) (insert (j, 0) L))
  have hnot1 : (i, (0 : Fin 2)) ∉ insert (j, 0) L := by simp [L, hij]
  have hnot2 : (j, (0 : Fin 2)) ∉ L := by simp [L]
  rw [sum_insert hnot1, sum_insert hnot2] at h1
  have h2 : 1 ≤ worth (hg0 hg) b (insert (i, 0) (insert (j, 0) L)) := by
    apply le_worth
    intro p
    by_cases hpi : p = i
    · subst hpi; simp [L, b, Pi2]
    · by_cases hpj : p = j
      · subst hpj; simp [L, b, Pi2, hpi]
      · simp [L, b, Pi2, hpi, hpj]
  linarith

end core

/-- Averaging over ordered pairs: if `a i j + a j i ≥ 1` for all `i ≠ j`, then some `j` has
`∑_{i ≠ j} a i j ≥ (g-1)/2`. -/
lemma exists_column (hg : 0 < g) (a : Fin g → Fin g → ℝ)
    (ha : ∀ i j, i ≠ j → 1 ≤ a i j + a j i) :
    ∃ j, ((g : ℝ) - 1) / 2 ≤ ∑ i ∈ univ.erase j, a i j := by
  have hsym : ∑ j, ∑ i ∈ univ.erase j, a i j = ∑ j, ∑ i ∈ univ.erase j, a j i := by
    simp only [sum_erase_eq_sub (mem_univ _)]
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
  have htot : (g : ℝ) * ((g : ℝ) - 1) ≤ 2 * ∑ j, ∑ i ∈ univ.erase j, a i j := by
    have : ∑ j : Fin g, ∑ i ∈ univ.erase j, (1 : ℝ) ≤
        ∑ j, ∑ i ∈ univ.erase j, (a i j + a j i) :=
      sum_le_sum fun j _ => sum_le_sum fun i hi => ha i j (ne_of_mem_erase hi)
    simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_add_distrib] at this
    rw [← hsym] at this
    have hg1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hg1] at this
    linarith
  by_contra hcon
  push Not at hcon
  have : ∑ j, ∑ i ∈ univ.erase j, a i j < ∑ _j : Fin g, ((g : ℝ) - 1) / 2 :=
    sum_lt_sum_of_nonempty ⟨⟨0, hg⟩, mem_univ _⟩ fun j _ => hcon j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- **Proposition (b), consequence form.** For `g ≥ 2` pools (`n = 2g` owners), every core
selection `q`, and every rule `y ≥ q` that is destruction-proof for single owners, some
profile `Π_j` has production `2` and `y_N(Π_j) ≥ (g+3)/4 · F(C)`. -/
theorem envelope_bound (hg : 2 ≤ g) (q y : Prof g → Ow g → ℝ)
    (hq : IsCoreSelection (hg0 hg) q) (hdp : SingleDP y)
    (hdom : ∀ b : Prof g, (∀ i, 0 ≤ b i) → ∀ o, q b o ≤ y b o) :
    ∃ j : Fin g, worth (hg0 hg) (Pi1 j) univ = 2 ∧
      ((g : ℝ) + 3) / 4 * worth (hg0 hg) (Pi1 j) univ ≤ ∑ o, y (Pi1 j) o := by
  set a : Fin g → Fin g → ℝ := fun i j => q (Pi2 i j) (i, 0)
  have ha : ∀ i j, i ≠ j → 1 ≤ a i j + a j i := by
    intro i j hij
    have := core_Pi2 hg hq hij
    simp only [a]
    rw [Pi2_comm j i]
    exact this
  obtain ⟨j, hj⟩ := exists_column (hg0 hg) a ha
  refine ⟨j, ?_, ?_⟩
  · apply le_antisymm
    · refine (worth_le _ _ univ j).trans (le_of_eq ?_)
      simp [Pi1]; norm_num
    · apply le_worth
      intro p
      by_cases hp : p = j
      · subst hp; simp [Pi1]; norm_num
      · simp [Pi1, hp]; norm_num
  have hW : worth (hg0 hg) (Pi1 j) univ = 2 := by
    apply le_antisymm
    · refine (worth_le _ _ univ j).trans (le_of_eq ?_)
      simp [Pi1]; norm_num
    · apply le_worth
      intro p
      by_cases hp : p = j
      · subst hp; simp [Pi1]; norm_num
      · simp [Pi1, hp]; norm_num
  rw [hW]
  have hb := Pi1_nonneg j
  -- owners of pool j
  obtain ⟨h0, h1⟩ := core_Pi1 hg hq j
  have hy0 : 1 ≤ y (Pi1 j) (j, 0) := h0.trans (hdom _ hb _)
  have hy1 : 1 ≤ y (Pi1 j) (j, 1) := h1.trans (hdom _ hb _)
  -- owners h_i of the other pools
  have hyi : ∀ i ∈ univ.erase j, a i j ≤ y (Pi1 j) (i, 0) := by
    intro i hi
    have hij : i ≠ j := ne_of_mem_erase hi
    have hd := hdp (Pi1 j) (i, 0) 1 hb (by norm_num) (by simp [Pi1, hij])
    rw [← Pi2_update hij] at hd
    exact (hdom _ (Pi2_nonneg i j) _).trans hd
  -- owners l_i of the other pools
  have hyl : ∀ o, 0 ≤ y (Pi1 j) o := fun o => (q_nonneg hg hq _ hb o).trans (hdom _ hb _)
  -- decompose the total
  have hsplit : ∑ o, y (Pi1 j) o = ∑ p : Fin g, (y (Pi1 j) (p, 0) + y (Pi1 j) (p, 1)) := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  have hpool : ∑ p : Fin g, (y (Pi1 j) (p, 0) + y (Pi1 j) (p, 1)) =
      (y (Pi1 j) (j, 0) + y (Pi1 j) (j, 1)) +
        ∑ p ∈ univ.erase j, (y (Pi1 j) (p, 0) + y (Pi1 j) (p, 1)) :=
    (add_sum_erase _ _ (mem_univ j)).symm
  have hrest : ∑ p ∈ univ.erase j, a p j ≤
      ∑ p ∈ univ.erase j, (y (Pi1 j) (p, 0) + y (Pi1 j) (p, 1)) :=
    sum_le_sum fun p hp => by linarith [hyi p hp, hyl (p, 1)]
  have : ((g : ℝ) + 3) / 4 * 2 = 2 + ((g : ℝ) - 1) / 2 := by ring
  rw [this, hsplit, hpool]
  linarith

/-- **The least monotone majorant (part (a) in this model).** With
`E_o(b) = sup_{0 ≤ a ≤ b_o} q_o(b with o's report replaced by a)`, the envelope dominates `q`
and is destruction-proof for single owners; hence `envelope_bound` applies to `E^q`. -/
noncomputable def envelope (q : Prof g → Ow g → ℝ) (b : Prof g) (o : Ow g) : ℝ :=
  sSup ((fun a => q (Function.update b o a) o) '' Set.Icc 0 (b o))

lemma worth_mono (hg : 0 < g) {b b' : Prof g} (hbb : ∀ o, b' o ≤ b o) (_hb' : ∀ o, 0 ≤ b' o)
    (S : Finset (Ow g)) : worth hg b' S ≤ worth hg b S := by
  apply le_worth
  intro j
  refine (worth_le hg b' S j).trans ?_
  gcongr <;> split_ifs <;> simp_all

lemma envelope_bdd (hg : 2 ≤ g) {q : Prof g → Ow g → ℝ} (hq : IsCoreSelection (hg0 hg) q)
    (b : Prof g) (hb : ∀ k, 0 ≤ b k) (o : Ow g) :
    BddAbove ((fun a => q (Function.update b o a) o) '' Set.Icc 0 (b o)) := by
  refine ⟨worth (hg0 hg) b univ, ?_⟩
  rintro _ ⟨a, ⟨ha0, hab⟩, rfl⟩
  set b' := Function.update b o a
  have hb' : ∀ k, 0 ≤ b' k := by
    intro k; by_cases hk : k = o
    · subst hk; simp [b', ha0]
    · simp [b', hk, hb k]
  have hle : ∀ k, b' k ≤ b k := by
    intro k; by_cases hk : k = o
    · subst hk; simp [b', hab]
    · simp [b', hk]
  have h1 : q b' o ≤ ∑ k, q b' k :=
    single_le_sum (fun k _ => q_nonneg hg hq b' hb' k) (mem_univ o)
  rw [(hq b' hb').1] at h1
  exact h1.trans (worth_mono (hg0 hg) hle hb' univ)

theorem envelope_ge (hg : 2 ≤ g) {q : Prof g → Ow g → ℝ} (hq : IsCoreSelection (hg0 hg) q)
    (b : Prof g) (hb : ∀ k, 0 ≤ b k) (o : Ow g) : q b o ≤ envelope q b o := by
  apply le_csSup (envelope_bdd hg hq b hb o)
  exact ⟨b o, ⟨hb o, le_rfl⟩, by simp⟩

theorem envelope_dp (hg : 2 ≤ g) {q : Prof g → Ow g → ℝ} (hq : IsCoreSelection (hg0 hg) q) :
    SingleDP (envelope q) := by
  intro b o a hb ha hab
  unfold envelope
  apply csSup_le_csSup (envelope_bdd hg hq b hb o)
  · exact ⟨_, ⟨a, ⟨ha, by simp⟩, rfl⟩⟩
  · rintro _ ⟨c, ⟨hc0, hca⟩, rfl⟩
    refine ⟨c, ⟨hc0, ?_⟩, ?_⟩
    · simp at hca; linarith
    · simp

/-- `E^q` is the least such rule: every rule `y ≥ q` that is destruction-proof for single
owners satisfies `y ≥ E^q`. -/
theorem envelope_least {q y : Prof g → Ow g → ℝ} (hdp : SingleDP y)
    (hdom : ∀ b : Prof g, (∀ i, 0 ≤ b i) → ∀ o, q b o ≤ y b o)
    (b : Prof g) (hb : ∀ k, 0 ≤ b k) (o : Ow g) : envelope q b o ≤ y b o := by
  unfold envelope
  refine csSup_le ⟨_, ⟨b o, ⟨hb o, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨a, ⟨ha0, hab⟩, rfl⟩
  have hb' : ∀ k, 0 ≤ Function.update b o a k := by
    intro k; by_cases hk : k = o
    · subst hk; simp [ha0]
    · simp [hk, hb k]
  exact (hdom _ hb' o).trans (hdp b o a hb ha0 hab)

/-- **Proposition (b) as stated, for the envelope `E^q`.** -/
theorem envelope_of_core_selection (hg : 2 ≤ g) (q : Prof g → Ow g → ℝ)
    (hq : IsCoreSelection (hg0 hg) q) :
    ∃ j : Fin g, worth (hg0 hg) (Pi1 j) univ = 2 ∧
      ((g : ℝ) + 3) / 4 * worth (hg0 hg) (Pi1 j) univ ≤ ∑ o, envelope q (Pi1 j) o :=
  envelope_bound hg q (envelope q) hq (envelope_dp hg hq)
    (fun b hb o => envelope_ge hg hq b hb o)

end Withholding.CoreEnvelope

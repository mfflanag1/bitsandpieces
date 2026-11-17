/-
Random three-sided assignment market: the deterministic reduction from core emptiness to the
LP gap (Section "The model", Lemma model-coreform, Proposition model-core and the remark on
blocking teams).

Three sectors `A, B, C` of `q` agents; a team is a triple `(a, b, c)`; team values `v e ≥ 0`
are arbitrary (the pair-additive random values are a special case).  Everything here is
deterministic and holds for every realisation of the values.
-/
import Mathlib

namespace TriangleCore

open Finset

open scoped Classical

variable {q : ℕ}

/-- A team: one agent from each sector. -/
abbrev Team (q : ℕ) := Fin q × Fin q × Fin q

/-- An agent: sector (`0 = A`, `1 = B`, `2 = C`) and index. -/
abbrev Agent (q : ℕ) := Fin 3 × Fin q

/-- The three members of a team. -/
def members (e : Team q) : Finset (Agent q) := {(0, e.1), (1, e.2.1), (2, e.2.2)}

/-- Payment to a team: `p(e) = p_a + p_b + p_c`. -/
def pe (p : Agent q → ℝ) (e : Team q) : ℝ := p (0, e.1) + p (1, e.2.1) + p (2, e.2.2)

lemma sum_members (p : Agent q → ℝ) (e : Team q) : ∑ a ∈ members e, p a = pe p e := by
  unfold members pe
  rw [sum_insert (by simp), sum_pair (by simp)]
  ring

/-- Two distinct teams of a packing share no agent. -/
def Disj (e f : Team q) : Prop := e.1 ≠ f.1 ∧ e.2.1 ≠ f.2.1 ∧ e.2.2 ≠ f.2.2

def IsPacking (P : Finset (Team q)) : Prop := ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disj e f

/-- A perfect assignment: `q` pairwise disjoint teams. -/
def IsPerfect (P : Finset (Team q)) : Prop := IsPacking P ∧ P.card = q

def value (v : Team q → ℝ) (P : Finset (Team q)) : ℝ := ∑ e ∈ P, v e

lemma diag_perfect : IsPerfect (univ.image fun i : Fin q => ((i, i, i) : Team q)) := by
  refine ⟨?_, ?_⟩
  · intro e he f hf hne
    simp only [mem_image, mem_univ, true_and] at he hf
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := hf
    have : i ≠ j := fun h => hne (by rw [h])
    exact ⟨this, this, this⟩
  · rw [card_image_of_injective _ (fun i j h => by simpa using h)]
    simp

/-- `T_q`: the best value of a perfect assignment. -/
noncomputable def T (v : Team q → ℝ) : ℝ :=
  (univ.filter (fun P : Finset (Team q) => IsPerfect P)).sup' ⟨_, mem_filter.2 ⟨mem_univ _, diag_perfect⟩⟩
    (value v)

lemma le_T (v : Team q → ℝ) {P : Finset (Team q)} (hP : IsPerfect P) : value v P ≤ T v :=
  le_sup' (value v) (mem_filter.2 ⟨mem_univ _, hP⟩)

lemma exists_T (v : Team q → ℝ) : ∃ P, IsPerfect P ∧ value v P = T v := by
  obtain ⟨P, hP, h⟩ := exists_mem_eq_sup' (s := univ.filter (fun P : Finset (Team q) => IsPerfect P))
    ⟨_, mem_filter.2 ⟨mem_univ _, diag_perfect⟩⟩ (value v)
  exact ⟨P, (mem_filter.1 hP).2, h.symm⟩

/-! ## A packing extends to a perfect assignment, so the grand coalition is worth `T_q` -/

lemma packing_card_le {P : Finset (Team q)} (hP : IsPacking P) : P.card ≤ q := by
  have hinj : Set.InjOn (fun e : Team q => e.1) P := by
    intro e he f hf h
    by_contra hne
    exact (hP e he f hf hne).1 h
  have := card_image_of_injOn hinj
  rw [← this]
  simpa using card_le_univ (P.image fun e : Team q => e.1)

lemma exists_free {s : Finset (Fin q)} (hs : s.card < q) : ∃ a, a ∉ s := by
  by_contra h
  push Not at h
  have : s = univ := eq_univ_of_forall h
  rw [this, card_univ, Fintype.card_fin] at hs
  exact lt_irrefl _ hs

/-- Every packing is contained in a perfect assignment. -/
theorem extend_packing : ∀ (k : ℕ) (P : Finset (Team q)), IsPacking P → q - P.card = k →
    ∃ P', P ⊆ P' ∧ IsPerfect P' := by
  intro k
  induction k with
  | zero =>
    intro P hP hk
    exact ⟨P, subset_rfl, hP, le_antisymm (packing_card_le hP) (by omega)⟩
  | succ k ih =>
    intro P hP hk
    have hlt : P.card < q := by omega
    obtain ⟨a, ha⟩ := exists_free (s := P.image fun e : Team q => e.1)
      ((card_image_le).trans_lt hlt)
    obtain ⟨b, hb⟩ := exists_free (s := P.image fun e : Team q => e.2.1)
      ((card_image_le).trans_lt hlt)
    obtain ⟨c, hc⟩ := exists_free (s := P.image fun e : Team q => e.2.2)
      ((card_image_le).trans_lt hlt)
    have hnew : ((a, b, c) : Team q) ∉ P := fun h => ha (mem_image.2 ⟨_, h, rfl⟩)
    have hP' : IsPacking (insert (a, b, c) P) := by
      intro e he f hf hne
      rw [mem_insert] at he hf
      rcases he with rfl | he <;> rcases hf with rfl | hf
      · exact absurd rfl hne
      · refine ⟨fun h => ha (mem_image.2 ⟨f, hf, h.symm⟩),
          fun h => hb (mem_image.2 ⟨f, hf, h.symm⟩), fun h => hc (mem_image.2 ⟨f, hf, h.symm⟩)⟩
      · refine ⟨fun h => ha (mem_image.2 ⟨e, he, h⟩),
          fun h => hb (mem_image.2 ⟨e, he, h⟩), fun h => hc (mem_image.2 ⟨e, he, h⟩)⟩
      · exact hP e he f hf hne
    obtain ⟨P', hsub, hperf⟩ := ih (insert (a, b, c) P) hP'
      (by rw [card_insert_of_notMem hnew]; omega)
    exact ⟨P', (subset_insert _ _).trans hsub, hperf⟩

/-- With nonnegative values, every packing is worth at most `T_q`: the worth of the grand
coalition (largest value of a set of disjoint teams) equals `T_q`. -/
theorem packing_le_T {v : Team q → ℝ} (hv : ∀ e, 0 ≤ v e) {P : Finset (Team q)}
    (hP : IsPacking P) : value v P ≤ T v := by
  obtain ⟨P', hsub, hperf⟩ := extend_packing _ P hP rfl
  exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hv e).trans (le_T v hperf)

/-! ## The core -/

/-- Core of the TU game in which a coalition is worth the largest value of a set of disjoint
teams inside it (the worth of the grand coalition is `T_q` by `packing_le_T`). -/
def InCore (v : Team q → ℝ) (p : Agent q → ℝ) : Prop :=
  ∑ a, p a = T v ∧ ∀ (S : Finset (Agent q)) (P : Finset (Team q)), IsPacking P →
    (∀ e ∈ P, members e ⊆ S) → value v P ≤ ∑ a ∈ S, p a

lemma members_disjoint {P : Finset (Team q)} (hP : IsPacking P) :
    (P : Set (Team q)).PairwiseDisjoint members := by
  intro e he f hf hne
  obtain ⟨h1, h2, h3⟩ := hP e he f hf hne
  rw [Function.onFun, disjoint_left]
  intro x hxe hxf
  simp only [members, mem_insert, mem_singleton] at hxe hxf
  rcases hxe with rfl | rfl | rfl <;> rcases hxf with h | h | h <;>
    simp_all [Prod.ext_iff]

/-- A nonnegative vector that pays every team at least its value pays every coalition at least
the value of any packing inside it. -/
lemma packing_le_sum {v : Team q → ℝ} {p : Agent q → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hpe : ∀ e, v e ≤ pe p e) {S : Finset (Agent q)} {P : Finset (Team q)} (hP : IsPacking P)
    (hS : ∀ e ∈ P, members e ⊆ S) : value v P ≤ ∑ a ∈ S, p a := by
  calc value v P ≤ ∑ e ∈ P, pe p e := sum_le_sum fun e _ => hpe e
    _ = ∑ e ∈ P, ∑ a ∈ members e, p a := by simp [sum_members]
    _ = ∑ a ∈ P.biUnion members, p a := (sum_biUnion (members_disjoint hP)).symm
    _ ≤ ∑ a ∈ S, p a :=
        sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 hS) fun a _ _ => hp a

/-- **Lemma (core form).** `p` is in the core iff `p ≥ 0`, `p(e) ≥ v(e)` for every team, and
`∑ p = T_q`. -/
theorem core_iff (v : Team q → ℝ) (p : Agent q → ℝ) :
    InCore v p ↔ (∀ a, 0 ≤ p a) ∧ (∀ e, v e ≤ pe p e) ∧ ∑ a, p a = T v := by
  constructor
  · rintro ⟨hsum, hcov⟩
    refine ⟨fun a => ?_, fun e => ?_, hsum⟩
    · have := hcov {a} ∅ (by simp [IsPacking]) (by simp)
      simpa [value] using this
    · have := hcov (members e) {e} (by simp [IsPacking]) (by simp)
      simpa [value, sum_members] using this
  · rintro ⟨hp, hpe, hsum⟩
    exact ⟨hsum, fun S P hP hS => packing_le_sum hp hpe hP hS⟩

/-! ## Fractional assignments and weak duality -/

/-- A fractional assignment: nonnegative team weights with unit load at every agent. -/
def IsFrac (x : Team q → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ i, ∑ e ∈ univ.filter (fun e : Team q => e.1 = i), x e = 1) ∧
    (∀ j, ∑ e ∈ univ.filter (fun e : Team q => e.2.1 = j), x e = 1) ∧
    (∀ k, ∑ e ∈ univ.filter (fun e : Team q => e.2.2 = k), x e = 1)

/-- Objective of the fractional relaxation. -/
def lpValue (v x : Team q → ℝ) : ℝ := ∑ e, v e * x e

lemma sum_load {x : Team q → ℝ} (f : Team q → Fin q) (hx : ∀ i, ∑ e ∈ univ.filter (fun e => f e = i), x e = 1)
    (g : Fin q → ℝ) : ∑ e, x e * g (f e) = ∑ i, g i := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun e _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (fun e he => by rw [(mem_filter.1 he).2]), ← sum_mul, hx i, one_mul]

/-- `∑_e x_e u(e) = ∑_i u_i` for a fractional assignment. -/
lemma sum_frac_pe {x : Team q → ℝ} (hx : IsFrac x) (u : Agent q → ℝ) :
    ∑ e, x e * pe u e = ∑ a, u a := by
  obtain ⟨-, hA, hB, hC⟩ := hx
  simp only [pe, mul_add, sum_add_distrib]
  rw [sum_load (fun e => e.1) hA (fun i => u (0, i)), sum_load (fun e => e.2.1) hB (fun j => u (1, j)),
    sum_load (fun e => e.2.2) hC (fun k => u (2, k))]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]

/-- **Weak duality**: a dual-feasible `u` (`u(e) ≥ v(e)` for all teams) bounds the value of
every fractional assignment. -/
theorem lp_le_dual {v x : Team q → ℝ} (hx : IsFrac x) {u : Agent q → ℝ}
    (hu : ∀ e, v e ≤ pe u e) : lpValue v x ≤ ∑ a, u a := by
  rw [← sum_frac_pe hx u]
  exact sum_le_sum fun e _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hu e) (hx.1 e)

/-- If the core is nonempty, no fractional assignment beats `T_q` (so `LP_q = T_q`). -/
theorem lp_le_T_of_core {v : Team q → ℝ} {p : Agent q → ℝ} (hp : InCore v p)
    {x : Team q → ℝ} (hx : IsFrac x) : lpValue v x ≤ T v := by
  obtain ⟨-, hpe, hsum⟩ := (core_iff v p).1 hp
  rw [← hsum]
  exact lp_le_dual hx hpe

/-- **The reduction used by the main theorem**: a positive gap (`LP_q > T_q`) makes the core
empty. -/
theorem core_empty_of_gap {v : Team q → ℝ} {x : Team q → ℝ} (hx : IsFrac x)
    (hgap : T v < lpValue v x) : ∀ p, ¬ InCore v p :=
  fun _p hp => absurd (lp_le_T_of_core hp hx) (not_le.2 hgap)

/-- **Blocking team**: for any `p` with `∑ p = T_q` and any fractional assignment `x`, some team
has `v(e) - p(e) ≥ (lpValue - T_q)/q`. -/
theorem exists_blocking_team (hq : 0 < q) {v : Team q → ℝ} {p : Agent q → ℝ}
    (hsum : ∑ a, p a = T v) {x : Team q → ℝ} (hx : IsFrac x) :
    ∃ e, (lpValue v x - T v) / q ≤ v e - pe p e := by
  have hmass : ∑ e, x e = q := by
    have := sum_load (fun e => e.1) hx.2.1 (fun _ => (1 : ℝ))
    simpa using this
  have hid : ∑ e, x e * (v e - pe p e) = lpValue v x - T v := by
    rw [← hsum, ← sum_frac_pe hx p]
    simp [lpValue, mul_sub, sum_sub_distrib, mul_comm]
  by_contra h
  push Not at h
  have : ∑ e, x e * (v e - pe p e) ≤ ∑ e, x e * ((lpValue v x - T v) / q) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e).le (hx.1 e)
  -- strictness from a team with positive weight
  obtain ⟨e0, he0⟩ : ∃ e, 0 < x e := by
    by_contra h0
    push Not at h0
    have : ∑ e, x e ≤ 0 := sum_nonpos fun e _ => h0 e
    rw [hmass] at this
    have : (0 : ℝ) < q := by exact_mod_cast hq
    linarith
  have hlt : ∑ e, x e * (v e - pe p e) < ∑ e, x e * ((lpValue v x - T v) / q) := by
    apply sum_lt_sum (fun e _ => mul_le_mul_of_nonneg_left (h e).le (hx.1 e))
    exact ⟨e0, mem_univ _, mul_lt_mul_of_pos_left (h e0) he0⟩
  rw [← sum_mul, hmass, hid] at hlt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mul_div_cancel₀ _ hqR.ne'] at hlt
  exact lt_irrefl _ hlt

/-! ## From a dual solution to a core allocation -/

/-- The normalisation in the proof of Proposition model-core: shift each sector so that its
minimum becomes `s/3`, where `s = m_A + m_B + m_C`. -/
noncomputable def secMin (hq : 0 < q) (u : Agent q → ℝ) (X : Fin 3) : ℝ :=
  univ.inf' ⟨⟨0, hq⟩, mem_univ _⟩ fun i : Fin q => u (X, i)

noncomputable def normalise (hq : 0 < q) (u : Agent q → ℝ) : Agent q → ℝ := fun a =>
  u a - secMin hq u a.1 + (secMin hq u 0 + secMin hq u 1 + secMin hq u 2) / 3

/-- If `u` is dual feasible and values are nonnegative, the normalised vector is nonnegative,
pays every team exactly `u(e)` and has the same total. -/
theorem normalise_spec (hq : 0 < q) {v : Team q → ℝ} (hv : ∀ e, 0 ≤ v e) {u : Agent q → ℝ}
    (hu : ∀ e, v e ≤ pe u e) :
    (∀ a, 0 ≤ normalise hq u a) ∧ (∀ e, pe (normalise hq u) e = pe u e) ∧
      ∑ a, normalise hq u a = ∑ a, u a := by
  set m := secMin hq u
  have hm : ∀ X i, m X ≤ u (X, i) := fun X i => inf'_le _ (mem_univ i)
  obtain ⟨iA, -, hA⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0, hq⟩, mem_univ _⟩ fun i : Fin q => u (0, i)
  obtain ⟨iB, -, hB⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0, hq⟩, mem_univ _⟩ fun i : Fin q => u (1, i)
  obtain ⟨iC, -, hC⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0, hq⟩, mem_univ _⟩ fun i : Fin q => u (2, i)
  have hs : 0 ≤ m 0 + m 1 + m 2 := by
    have := (hv (iA, iB, iC)).trans (hu (iA, iB, iC))
    simp only [pe] at this
    have e0 : m 0 = u (0, iA) := hA
    have e1 : m 1 = u (1, iB) := hB
    have e2 : m 2 = u (2, iC) := hC
    linarith
  refine ⟨fun a => ?_, fun e => ?_, ?_⟩
  · simp only [normalise]
    have := hm a.1 a.2
    have : u a = u (a.1, a.2) := rfl
    linarith
  · simp only [pe, normalise]
    ring
  · simp only [normalise, sum_add_distrib, sum_sub_distrib]
    have : ∑ a : Agent q, m a.1 = ∑ X : Fin 3, ∑ _i : Fin q, m X := by
      rw [Fintype.sum_prod_type]
    rw [this]
    simp [Fin.sum_univ_three]
    ring

/-- **Core nonemptiness via the dual.** The core is nonempty iff some dual-feasible vector has
total at most `T_q`.  (With LP strong duality, which is not formalised here, the right side
says `LP_q = T_q`.) -/
theorem core_nonempty_iff_dual (hq : 0 < q) {v : Team q → ℝ} (hv : ∀ e, 0 ≤ v e) :
    (∃ p, InCore v p) ↔ ∃ u : Agent q → ℝ, (∀ e, v e ≤ pe u e) ∧ ∑ a, u a ≤ T v := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨-, hpe, hsum⟩ := (core_iff v p).1 hp
    exact ⟨p, hpe, hsum.le⟩
  · rintro ⟨u, hu, hle⟩
    obtain ⟨hnn, hpe, hsum⟩ := normalise_spec hq hv hu
    refine ⟨normalise hq u, (core_iff v _).2 ⟨hnn, fun e => (hu e).trans (hpe e).ge, ?_⟩⟩
    apply le_antisymm (hsum ▸ hle)
    obtain ⟨P, hP, hval⟩ := exists_T v
    rw [← hval]
    have := packing_le_sum (S := univ) hnn (fun e => (hu e).trans (hpe e).ge) hP.1
      (fun e _ => subset_univ _)
    exact this

end TriangleCore

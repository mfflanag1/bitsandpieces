import Mathlib.Tactic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Potential rounding for two-player positive shortest-path games

Model (Boros–Elbassioni–Gurvich–Vyalyi, arXiv:2410.09257, §1.1):
a finite multigraph with arc type `E`, tail and head maps, an owner
`owner : V → Fin 2` for every vertex (ignored at terminals), and arc costs
`c : Fin 2 → E → ℝ`. A vertex is *terminal* iff it has no outgoing arc.
A pure stationary profile is a map `σ : V → E` choosing an outgoing arc at
every nonterminal vertex. Its play from `s` is the walk obtained by following
`σ` until a terminal is reached; `Follows σ s l` says that the arc list `l`
is that play and that it reaches a terminal. Plays that never reach a
terminal (lassos) cost `+∞` to both players, so they never improve on a
terminating play and need not be represented.
-/

set_option linter.unusedSectionVars false

open Finset

namespace TerminatingNash

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

section Model

variable (tail head : E → V)

/-- A vertex is terminal iff no arc leaves it. -/
def IsTerm (v : V) : Prop := ∀ e, tail e ≠ v

/-- A profile is valid if it chooses an outgoing arc at every nonterminal. -/
def Valid (σ : V → E) : Prop := ∀ v, ¬ IsTerm tail v → tail (σ v) = v

/-- `Follows σ v l`: following `σ` from `v` produces the finite arc list `l`
and ends at a terminal. -/
inductive Follows (σ : V → E) : V → List E → Prop
  | nil {v : V} : IsTerm tail v → Follows σ v []
  | cons {v : V} {l : List E} : ¬ IsTerm tail v → Follows σ (head (σ v)) l →
      Follows σ v (σ v :: l)

/-- `Walk v l`: the arc list `l` is a directed walk from `v` ending at a
terminal (no strategy constraint). -/
inductive Walk : V → List E → Prop
  | nil {v : V} : IsTerm tail v → Walk v []
  | cons {e : E} {l : List E} : Walk (head e) l → Walk (tail e) (e :: l)

/-- `v` can reach a terminal. -/
def Reach (v : V) : Prop := ∃ l, Walk tail head v l

/-- Player `i` replaces its choices by those of `σ'`; the other player keeps `σ`. -/
def deviate (owner : V → Fin 2) (i : Fin 2) (σ' σ : V → E) : V → E :=
  fun v => if owner v = i then σ' v else σ v

/-- Total cost of an arc list for player `i`. -/
def pathCost (c : Fin 2 → E → ℝ) (i : Fin 2) (l : List E) : ℝ := (l.map (c i)).sum

/-- Reduced cost of arc `e` for player `i` under potentials `φ`. -/
def rc (c : Fin 2 → E → ℝ) (φ : Fin 2 → V → ℝ) (i : Fin 2) (e : E) : ℝ :=
  c i e + φ i (head e) - φ i (tail e)

/-- **Terminal Nash equilibrium from `s`** in the sense of BEGV: the play of
`σ` from `s` reaches a terminal, and no player can strictly lower the cost of
the play by changing its own stationary strategy (a deviation whose play does
not terminate costs `+∞` and is never an improvement). -/
def IsTerminalNE (owner : V → Fin 2) (c : Fin 2 → E → ℝ) (s : V) (σ : V → E) : Prop :=
  Valid tail σ ∧ (∃ P, Follows tail head σ s P) ∧
  ∀ (i : Fin 2) (σ' : V → E), Valid tail σ' →
    ∀ P Q, Follows tail head σ s P → Follows tail head (deviate owner i σ' σ) s Q →
      pathCost c i P ≤ pathCost c i Q

end Model

/-! ### Basic facts about plays -/

section Plays

variable {tail head : E → V}

theorem Follows.cons_inv {σ : V → E} {u : V} {e : E} {l : List E}
    (h : Follows tail head σ u (e :: l)) :
    e = σ u ∧ ¬ IsTerm tail u ∧ Follows tail head σ (head e) l := by
  cases h with
  | cons hn h' => exact ⟨rfl, hn, h'⟩

theorem Follows.unique {σ : V → E} {v : V} {l₁ l₂ : List E}
    (h₁ : Follows tail head σ v l₁) (h₂ : Follows tail head σ v l₂) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | nil ht =>
    cases h₂ with
    | nil _ => rfl
    | cons hn _ => exact absurd ht hn
  | cons hn _ ih =>
    cases h₂ with
    | nil ht => exact absurd ht hn
    | cons _ h => rw [ih h]

theorem Follows.suffix {σ : V → E} :
    ∀ {v : V} (l₁ l₂ : List E), Follows tail head σ v (l₁ ++ l₂) →
      ∃ u, Follows tail head σ u l₂
  | v, [], l₂, h => ⟨v, h⟩
  | _, _ :: l₁, l₂, h => by
    cases h with
    | cons _ h' => exact Follows.suffix l₁ l₂ h'

/-- A terminating stationary play never repeats an arc. -/
theorem Follows.nodup {σ : V → E} {v : V} {l : List E}
    (h : Follows tail head σ v l) : l.Nodup := by
  induction h with
  | nil _ => exact List.nodup_nil
  | @cons v l hn hl ih =>
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    obtain ⟨u, hu⟩ := Follows.suffix l₁ (σ v :: l₂) hl
    obtain ⟨-, -, hu'⟩ := hu.cons_inv
    have := Follows.unique hu' hl
    have hlen := congrArg List.length this
    simp at hlen
    omega

theorem Follows.walk {σ : V → E} (hσ : Valid tail σ) {v : V} {l : List E}
    (h : Follows tail head σ v l) : Walk tail head v l := by
  induction h with
  | nil ht => exact Walk.nil ht
  | @cons v l hn _ ih =>
    have := Walk.cons (tail := tail) ih
    rwa [hσ v hn] at this

theorem Walk.reach {v : V} {l : List E} (h : Walk tail head v l) : Reach tail head v :=
  ⟨l, h⟩

theorem Follows.mem_spec {σ : V → E} (hσ : Valid tail σ) {v : V} {l : List E}
    (h : Follows tail head σ v l) :
    ∀ e ∈ l, e = σ (tail e) ∧ ¬ IsTerm tail (tail e) ∧
      Reach tail head (head e) ∧ Reach tail head (tail e) := by
  induction h with
  | nil _ => simp
  | @cons v l hn hl ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · have ht : tail (σ v) = v := hσ v hn
      refine ⟨by rw [ht], by rw [ht]; exact hn, (hl.walk hσ).reach, ?_⟩
      exact (Walk.cons (hl.walk hσ)).reach
    · exact ih e he

/-- Telescoping of reduced costs along a walk to a terminal. -/
theorem Walk.telescope {c : Fin 2 → E → ℝ} {φ : Fin 2 → V → ℝ}
    (hterm : ∀ i v, IsTerm tail v → φ i v = 0) (i : Fin 2) {v : V} {l : List E}
    (h : Walk tail head v l) :
    pathCost c i l = (l.map (rc tail head c φ i)).sum + φ i v := by
  induction h with
  | nil ht => simp [pathCost, hterm i _ ht]
  | @cons e l _ ih =>
    simp only [pathCost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; unfold rc; ring

theorem Follows.congr {σ τ : V → E} (hσ : Valid tail σ) {v : V} {l : List E}
    (h : Follows tail head σ v l) (heq : ∀ e ∈ l, τ (tail e) = σ (tail e)) :
    Follows tail head τ v l := by
  induction h with
  | nil ht => exact Follows.nil ht
  | @cons v l hn hl ih =>
    have hv : τ v = σ v := by
      have := heq (σ v) List.mem_cons_self
      rwa [hσ v hn] at this
    have ih' := ih (fun e he => heq e (List.mem_cons_of_mem _ he))
    rw [← hv] at ih' ⊢
    exact Follows.cons hn ih'

end Plays

/-! ### The rounding lemma -/

/-- Hypotheses of the rounding lemma: a weakening of conditions (L1)–(L3) of
BEGV Lemma 9, stated for reduced costs `rc` and required only at vertices
that can reach a terminal. (L3) is weakened from `= 0` to `≥ 0`. -/
structure RoundingData (tail head : E → V) (owner : V → Fin 2) (c : Fin 2 → E → ℝ)
    (φ : Fin 2 → V → ℝ) : Prop where
  pos : ∀ i e, 0 < c i e
  term : ∀ i v, IsTerm tail v → φ i v = 0
  /-- (L1): the owner's reduced costs are nonnegative on arcs into the live set. -/
  owner_nonneg : ∀ e, Reach tail head (head e) → 0 ≤ rc tail head c φ (owner (tail e)) e
  /-- (L2): some live arc has nonpositive reduced cost for both players. -/
  both_nonpos : ∀ v, ¬ IsTerm tail v → Reach tail head v →
    ∃ e, tail e = v ∧ Reach tail head (head e) ∧ ∀ j, rc tail head c φ j e ≤ 0
  /-- (L3'): some arc has nonnegative reduced cost for the non-owner. -/
  other_nonneg : ∀ v, ¬ IsTerm tail v → Reach tail head v →
    ∃ e, tail e = v ∧ ∀ j, j ≠ owner v → 0 ≤ rc tail head c φ j e

section Rounding

variable {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ} {φ : Fin 2 → V → ℝ}

theorem exists_out {v : V} (h : ¬ IsTerm tail v) : ∃ e, tail e = v := by
  simpa [IsTerm] using h

open Classical in
/-- An arbitrary outgoing arc at nonterminals. -/
noncomputable def anyArc [Nonempty E] (tail : E → V) (v : V) : E :=
  if h : ¬ IsTerm tail v then Classical.choose (exists_out h) else Classical.arbitrary E

theorem anyArc_tail [Nonempty E] {v : V} (h : ¬ IsTerm tail v) : tail (anyArc tail v) = v := by
  unfold anyArc; rw [dif_pos h]; exact Classical.choose_spec (exists_out h)

open Classical in
/-- First-type choice: an arc nonpositive for both players. -/
noncomputable def firstArc [Nonempty E] (D : RoundingData tail head owner c φ) (v : V) : E :=
  if h : ¬ IsTerm tail v ∧ Reach tail head v then Classical.choose (D.both_nonpos v h.1 h.2)
  else anyArc tail v

open Classical in
/-- Second-type choice: an arc nonnegative for the non-owner. -/
noncomputable def secondArc [Nonempty E] (D : RoundingData tail head owner c φ) (v : V) : E :=
  if h : ¬ IsTerm tail v ∧ Reach tail head v then Classical.choose (D.other_nonneg v h.1 h.2)
  else anyArc tail v

variable [Nonempty E] (D : RoundingData tail head owner c φ)

theorem firstArc_tail {v : V} (h : ¬ IsTerm tail v) : tail (firstArc D v) = v := by
  unfold firstArc
  split_ifs with h'
  · exact (Classical.choose_spec (D.both_nonpos v h'.1 h'.2)).1
  · exact anyArc_tail h

theorem firstArc_spec {v : V} (h : ¬ IsTerm tail v) (hr : Reach tail head v) :
    Reach tail head (head (firstArc D v)) ∧ ∀ j, rc tail head c φ j (firstArc D v) ≤ 0 := by
  unfold firstArc
  rw [dif_pos ⟨h, hr⟩]
  exact (Classical.choose_spec (D.both_nonpos v h hr)).2

theorem secondArc_tail {v : V} (h : ¬ IsTerm tail v) : tail (secondArc D v) = v := by
  unfold secondArc
  split_ifs with h'
  · exact (Classical.choose_spec (D.other_nonneg v h'.1 h'.2)).1
  · exact anyArc_tail h

theorem secondArc_spec {v : V} (h : ¬ IsTerm tail v) (hr : Reach tail head v) :
    ∀ j, j ≠ owner v → 0 ≤ rc tail head c φ j (secondArc D v) := by
  unfold secondArc
  rw [dif_pos ⟨h, hr⟩]
  exact (Classical.choose_spec (D.other_nonneg v h hr)).2

theorem firstArc_valid : Valid tail (firstArc D) := fun _ h => firstArc_tail D h

/-- Following first-type arcs from a live vertex reaches a terminal: player 0's
potential strictly decreases along first-type arcs (positivity of costs). -/
theorem exists_first_play :
    ∀ n, ∀ v, (univ.filter (fun w => φ 0 w < φ 0 v)).card = n → Reach tail head v →
      ∃ P, Follows tail head (firstArc D) v P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hr
    by_cases ht : IsTerm tail v
    · exact ⟨[], Follows.nil ht⟩
    · obtain ⟨hr', hneg⟩ := firstArc_spec D ht hr
      set w := head (firstArc D v)
      have hlt : φ 0 w < φ 0 v := by
        have h0 := hneg 0
        have hp := D.pos 0 (firstArc D v)
        unfold rc at h0
        rw [firstArc_tail D ht] at h0
        linarith
      have hcard : (univ.filter (fun x => φ 0 x < φ 0 w)).card <
          (univ.filter (fun x => φ 0 x < φ 0 v)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨w, ?_, ?_⟩
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          linarith
        · simp [hlt]
        · simp
      obtain ⟨P, hP⟩ := ih _ (hn ▸ hcard) w rfl hr'
      exact ⟨_, Follows.cons ht hP⟩

open Classical in
/-- The rounded profile: first-type arcs along the play `P`, second-type arcs off it. -/
noncomputable def roundProfile (P : List E) (v : V) : E :=
  if ∃ e ∈ P, tail e = v then firstArc D v else secondArc D v

theorem roundProfile_valid (P : List E) : Valid tail (roundProfile D P) := by
  intro v h
  unfold roundProfile
  split_ifs
  · exact firstArc_tail D h
  · exact secondArc_tail D h

include D in
/-- **Rounding lemma.** Under the (weakened) BEGV Lemma 9 conditions on
potentials, every vertex that can reach a terminal admits a pure stationary
terminal Nash equilibrium. -/
theorem rounding (s : V) (hs : Reach tail head s) :
    ∃ σ, IsTerminalNE tail head owner c s σ := by
  obtain ⟨P, hP⟩ := exists_first_play D _ s rfl hs
  have hPspec := hP.mem_spec (firstArc_valid D)
  refine ⟨roundProfile D P, roundProfile_valid D P, ⟨P, ?_⟩, ?_⟩
  · refine hP.congr (firstArc_valid D) fun e he => ?_
    unfold roundProfile
    rw [if_pos ⟨e, he, rfl⟩]
  · intro i σ' hσ' P' Q hP' hQ
    have hPσ : Follows tail head (roundProfile D P) s P := by
      refine hP.congr (firstArc_valid D) fun e he => ?_
      unfold roundProfile
      rw [if_pos ⟨e, he, rfl⟩]
    rw [Follows.unique hP' hPσ]
    have hdv : Valid tail (deviate owner i σ' (roundProfile D P)) := by
      intro v h
      unfold deviate
      split_ifs
      · exact hσ' v h
      · exact roundProfile_valid D P v h
    have hQspec := hQ.mem_spec hdv
    -- telescoping
    have tP := (hP.walk (firstArc_valid D)).telescope (c := c) (φ := φ) D.term i
    have tQ := (hQ.walk hdv).telescope (c := c) (φ := φ) D.term i
    rw [tP, tQ]
    rw [← List.sum_toFinset _ hP.nodup, ← List.sum_toFinset _ hQ.nodup]
    set A := P.toFinset
    set B := Q.toFinset
    have hA : ∀ e ∈ A \ B, rc tail head c φ i e ≤ 0 := by
      intro e he
      have heP : e ∈ P := List.mem_toFinset.1 (mem_sdiff.1 he).1
      obtain ⟨he1, hn, -, hr⟩ := hPspec e heP
      rw [he1]
      exact (firstArc_spec D hn hr).2 i
    have hB : ∀ e ∈ B \ A, 0 ≤ rc tail head c φ i e := by
      intro e he
      have heQ : e ∈ Q := List.mem_toFinset.1 (mem_sdiff.1 he).1
      have heP : e ∉ P := fun h => (mem_sdiff.1 he).2 (List.mem_toFinset.2 h)
      obtain ⟨he1, hn, hrh, hr⟩ := hQspec e heQ
      by_cases ho : owner (tail e) = i
      · have := D.owner_nonneg e hrh
        rwa [ho] at this
      · have he2 : e = roundProfile D P (tail e) := by
          have h := he1
          simp only [deviate, if_neg ho] at h
          exact h
        by_cases hon : ∃ e' ∈ P, tail e' = tail e
        · exfalso
          obtain ⟨e', he'P, he't⟩ := hon
          have h1 : e = firstArc D (tail e) := by
            have h := he2
            unfold roundProfile at h
            rwa [if_pos ⟨e', he'P, he't⟩] at h
          have h2 : e' = firstArc D (tail e') := (hPspec e' he'P).1
          rw [he't] at h2
          exact heP (h1 ▸ h2 ▸ he'P)
        · have h1 : e = secondArc D (tail e) := by
            have h := he2
            unfold roundProfile at h
            rwa [if_neg hon] at h
          have := secondArc_spec D hn hr i (fun h => ho h.symm)
          rwa [← h1] at this
    have sA := Finset.sum_inter_add_sum_sdiff A B (rc tail head c φ i)
    have sB := Finset.sum_inter_add_sum_sdiff B A (rc tail head c φ i)
    rw [Finset.inter_comm] at sB
    have nA := Finset.sum_nonpos hA
    have nB := Finset.sum_nonneg hB
    linarith

end Rounding

end TerminatingNash

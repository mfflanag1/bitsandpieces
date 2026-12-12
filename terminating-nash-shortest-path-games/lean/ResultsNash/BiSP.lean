import ResultsNash.Unconditional

/-!
# The finite-path form of BEGV Conjecture 5

See arXiv:2410.09257v4, §1.2. The two unions of reduced-graph shortest
paths have a common finite path. Terminal vertices need no action, so
this wrapper covers the all-terminal case without requiring an arc.
-/

set_option linter.unusedSectionVars false

namespace TerminatingNash

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A simple path to a terminal, represented by its arc list.
The endpoint cannot equal an earlier tail because it is terminal. -/
def SimpleTermPath (tail head : E → V) (s : V) (P : List E) : Prop :=
  Walk tail head s P ∧ (P.map tail).Nodup

/-- An action specification only on the other player's nonterminals. -/
abbrev OpponentChoices (tail : E → V) (owner : V → Fin 2) (i : Fin 2) :=
  ∀ v, ¬ IsTerm tail v → owner v ≠ i → E

def OpponentChoices.Valid (tail : E → V) (owner : V → Fin 2) (i : Fin 2)
    (σ : OpponentChoices tail owner i) : Prop :=
  ∀ v hv hi, tail (σ v hv hi) = v

/-- A path survives the reduced graph for player i if all other-player
arcs agree with the fixed choices. -/
def ReducedPath (tail head : E → V) (owner : V → Fin 2) (s : V) (i : Fin 2)
    (σ : OpponentChoices tail owner i) (P : List E) : Prop :=
  SimpleTermPath tail head s P ∧
    ∀ e ∈ P, ∀ hi : owner (tail e) ≠ i, σ (tail e) (fun h => h e rfl) hi = e

/-- The finite elements of P_i in BEGV §1.2. The infinity symbol is
omitted, since Conjecture 5 expressly requires a finite common path. -/
def finiteShortestPaths (tail head : E → V) (owner : V → Fin 2)
    (c : Fin 2 → E → ℝ) (s : V) (i : Fin 2) : Set (List E) :=
  {P | ∃ σ : OpponentChoices tail owner i, OpponentChoices.Valid tail owner i σ ∧
    ReducedPath tail head owner s i σ P ∧
    ∀ Q, ReducedPath tail head owner s i σ Q → pathCost c i P ≤ pathCost c i Q}

variable {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
  {s : V} {P Q : List E}

theorem Follows.simpleTermPath {σ : V → E} (hσ : Valid tail σ)
    (hP : Follows tail head σ s P) : SimpleTermPath tail head s P := by
  refine ⟨hP.walk hσ, (List.nodup_map_iff_inj_on hP.nodup).2 ?_⟩
  intro e he f hf et
  have hpe := (hP.mem_spec hσ e he).1
  have hpf := (hP.mem_spec hσ f hf).1
  exact hpe.trans ((congrArg σ et).trans hpf.symm)

/-- The converse realization principle, with a prescribed total profile. -/
theorem Walk.follows_of_eq_at_tail {σ : V → E} (h : Walk tail head s P) :
    (∀ e ∈ P, σ (tail e) = e) → Follows tail head σ s P := by
  induction h with
  | nil ht => intro _; exact Follows.nil ht
  | @cons e l _ ih =>
    intro he
    have hfirst := he e List.mem_cons_self
    have htail : ¬ IsTerm tail (tail e) := fun h => h e rfl
    have hhead := ih fun f hf => he f (List.mem_cons_of_mem _ hf)
    have h0 : Follows tail head σ (tail e) (σ (tail e) :: l) :=
      Follows.cons htail (by simpa only [hfirst] using hhead)
    simpa only [hfirst] using h0

/-- Extend simple path edges to a valid stationary profile using the
old profile where no edge of the path is present. -/
theorem SimpleTermPath.exists_extension (hP : SimpleTermPath tail head s P)
    {σ : V → E} (hσ : Valid tail σ) :
    ∃ τ : V → E, Valid tail τ ∧ ∀ e ∈ P, τ (tail e) = e := by
  classical
  let τ : V → E := fun v =>
    if h : ∃ e ∈ P, tail e = v then Classical.choose h else σ v
  refine ⟨τ, ?_, ?_⟩
  · intro v hv
    by_cases h : ∃ e ∈ P, tail e = v
    · rw [show τ v = Classical.choose h by simp [τ, h]]
      exact (Classical.choose_spec h).2
    · simpa [τ, h] using hσ v hv
  · intro e he
    have h : ∃ f ∈ P, tail f = tail e := ⟨e, he, rfl⟩
    rw [show τ (tail e) = Classical.choose h by simp [τ, h]]
    exact List.inj_on_of_nodup_map hP.2 (Classical.choose_spec h).1 he
      (Classical.choose_spec h).2

theorem IsTerminalNE.follows_mem_finiteShortestPaths {σ : V → E}
    (h : IsTerminalNE tail head owner c s σ) (hP : Follows tail head σ s P)
    (i : Fin 2) : P ∈ finiteShortestPaths tail head owner c s i := by
  classical
  let η : OpponentChoices tail owner i := fun v _ _ => σ v
  refine ⟨η, fun v hv _ => h.1 v hv, ⟨hP.simpleTermPath h.1, ?_⟩, ?_⟩
  · intro e he _
    exact (hP.mem_spec h.1 e he).1.symm
  · intro Q hQ
    obtain ⟨τ, hv, hτ⟩ := hQ.1.exists_extension h.1
    have hF : Follows tail head (deviate owner i τ σ) s Q := by
      apply hQ.1.1.follows_of_eq_at_tail
      intro e he
      by_cases hi : owner (tail e) = i
      · simpa [deviate, hi] using hτ e he
      · simpa [deviate, hi, η] using hQ.2 e he hi
    exact h.2.2 i τ hv P Q hP hF

/-- BEGV Conjecture 5 (finite part), including the empty arc type. -/
theorem biSP_conjecture5 (pos : ∀ i e, 0 < c i e) (hs : Reach tail head s) :
    (finiteShortestPaths tail head owner c s 0 ∩
      finiteShortestPaths tail head owner c s 1).Nonempty := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    have ht : IsTerm tail s := fun e => isEmptyElim e
    have hp : ∀ i, [] ∈ finiteShortestPaths tail head owner c s i := by
      intro i
      let η : OpponentChoices tail owner i := fun _ hv _ => (hv fun e => isEmptyElim e).elim
      refine ⟨η, fun _ h _ => (h fun e => isEmptyElim e).elim,
        ⟨⟨Walk.nil ht, List.nodup_nil⟩, by simp⟩, ?_⟩
      intro Q _
      cases Q with
      | nil => exact le_rfl
      | cons e _ => exact isEmptyElim e
    exact ⟨[], hp 0, hp 1⟩
  | inr hE =>
    obtain ⟨σ, hσ⟩ := main_unconditional (owner := owner) pos s hs
    obtain ⟨P, hP⟩ := hσ.2.1
    exact ⟨P, hσ.follows_mem_finiteShortestPaths hP 0,
      hσ.follows_mem_finiteShortestPaths hP 1⟩

/-- Conversely, a common finite shortest path glues the two opponent
choices into a stationary terminal equilibrium in the original model. -/
theorem terminalNE_of_common_finiteShortestPath [Nonempty E]
    (h₀ : P ∈ finiteShortestPaths tail head owner c s 0)
    (h₁ : P ∈ finiteShortestPaths tail head owner c s 1) :
    ∃ σ, IsTerminalNE tail head owner c s σ ∧ Follows tail head σ s P := by
  classical
  obtain ⟨η₀, hv₀, hp₀, hmin₀⟩ := h₀
  obtain ⟨η₁, hv₁, hp₁, hmin₁⟩ := h₁
  let σ : V → E := fun v =>
    if hv : IsTerm tail v then Classical.arbitrary E
    else if hi : owner v = 0 then η₁ v hv (hi ▸ (by decide : (0 : Fin 2) ≠ 1))
    else η₀ v hv hi
  have hvalid : Valid tail σ := by
    intro v hv
    by_cases hi : owner v = 0
    · simpa [σ, hv, hi] using hv₁ v hv (hi ▸ (by decide : (0 : Fin 2) ≠ 1))
    · simpa [σ, hv, hi] using hv₀ v hv hi
  have hkeep₀ (e : E) (hi : owner (tail e) ≠ 0) :
      σ (tail e) = η₀ (tail e) (fun h => h e rfl) hi := by
    have hnt : ¬ IsTerm tail (tail e) := fun h => h e rfl
    simp [σ, hnt, hi]
  have hkeep₁ (e : E) (hi : owner (tail e) ≠ 1) :
      σ (tail e) = η₁ (tail e) (fun h => h e rfl) hi := by
    have hnt : ¬ IsTerm tail (tail e) := fun h => h e rfl
    have hcases : ∀ i : Fin 2, i ≠ 1 → i = 0 := by decide
    have he := hcases (owner (tail e)) hi
    simp [σ, hnt, he]
  have hp : Follows tail head σ s P := by
    apply hp₀.1.1.follows_of_eq_at_tail
    intro e he
    by_cases hi : owner (tail e) = 0
    · have hi' : owner (tail e) ≠ 1 := hi ▸ (by decide : (0 : Fin 2) ≠ 1)
      exact (hkeep₁ e hi').trans (hp₁.2 e he hi')
    · exact (hkeep₀ e hi).trans (hp₀.2 e he hi)
  refine ⟨σ, ⟨hvalid, ⟨P, hp⟩, ?_⟩, hp⟩
  intro i τ hτ P' Q hP' hQ
  rw [hP'.unique hp]
  have hdv : Valid tail (deviate owner i τ σ) := by
    intro v hv
    by_cases hi : owner v = i
    · simpa [deviate, hi] using hτ v hv
    · simpa [deviate, hi] using hvalid v hv
  have hsimple := hQ.simpleTermPath hdv
  have hdeviate (e : E) (he : e ∈ Q) (hi : owner (tail e) ≠ i) :
      σ (tail e) = e := by
    simpa [deviate, hi] using (hQ.mem_spec hdv e he).1.symm
  fin_cases i
  · apply hmin₀ Q
    refine ⟨hsimple, ?_⟩
    intro e he hi
    exact (hkeep₀ e hi).symm.trans (hdeviate e he hi)
  · apply hmin₁ Q
    refine ⟨hsimple, ?_⟩
    intro e he hi
    exact (hkeep₁ e hi).symm.trans (hdeviate e he hi)

theorem terminalNE_iff_common_finiteShortestPath [Nonempty E] :
    (∃ σ, IsTerminalNE tail head owner c s σ) ↔
    (finiteShortestPaths tail head owner c s 0 ∩
      finiteShortestPaths tail head owner c s 1).Nonempty := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨P, hP⟩ := hσ.2.1
    exact ⟨P, hσ.follows_mem_finiteShortestPaths hP 0,
      hσ.follows_mem_finiteShortestPaths hP 1⟩
  · rintro ⟨P, h₀, h₁⟩
    obtain ⟨σ, hσ, _⟩ := terminalNE_of_common_finiteShortestPath h₀ h₁
    exact ⟨σ, hσ⟩

#print axioms TerminatingNash.terminalNE_iff_common_finiteShortestPath

#print axioms TerminatingNash.biSP_conjecture5

end TerminatingNash

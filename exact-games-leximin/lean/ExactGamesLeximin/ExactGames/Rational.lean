import ExactGamesLeximin.ExactGames.Staged

/-!
# Rational games read over `ℝ`, and finite checks by kernel evaluation

The example games have rational (integer) worths.  Each finite fact (a worth, core
membership of a rational vector, zero-normalization, indecomposability, integrality) is
checked over `ℚ` by `decide +kernel` and transferred to the real game by the lemmas below.
-/

namespace ExactGames

open Finset

variable {n : ℕ}

/-- A rational game viewed as a real game. -/
def castGame (vq : Finset (Fin n) → ℚ) : Finset (Fin n) → ℝ := fun S => (vq S : ℝ)

/-- Rational lower envelope. -/
def envQ {k : ℕ} (hk : 0 < k) (G : Fin k → Fin n → ℚ) : Finset (Fin n) → ℚ :=
  fun S => (univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, mem_univ _⟩ (fun j => ∑ i ∈ S, G j i)

lemma envelope_cast {k : ℕ} (hk : 0 < k) (G : Fin k → Fin n → ℚ) :
    envelope hk (fun j i => (G j i : ℝ)) = castGame (envQ hk G) := by
  funext S
  simp only [envelope, castGame, envQ]
  rw [Finset.apply_inf'_eq_inf'_comp _ (fun q : ℚ => (q : ℝ))
    (fun a b => Monotone.map_inf Rat.cast_mono a b)]
  congr 1
  funext j
  simp [xs]

lemma castGame_val {vq : Finset (Fin n) → ℚ} {S : Finset (Fin n)} {q : ℚ} (h : vq S = q) :
    castGame vq S = q := by simp [castGame, h]

lemma mem_core_cast {vq : Finset (Fin n) → ℚ} (xq : Fin n → ℚ)
    (h : ∑ i, xq i = vq univ ∧ ∀ S, vq S ≤ ∑ i ∈ S, xq i) :
    (fun i => (xq i : ℝ)) ∈ Core (castGame vq) := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [xs, castGame]; exact_mod_cast h.1
  · simp only [xs, castGame]; exact_mod_cast h.2 S

/-- Exactness from one explicit rational core allocation per coalition. -/
lemma exact_of_cert {vq : Finset (Fin n) → ℚ} (cert : Finset (Fin n) → Fin n → ℚ)
    (h : ∀ S : Finset (Fin n), S.Nonempty →
      (∑ i, cert S i = vq univ ∧ ∀ T, vq T ≤ ∑ i ∈ T, cert S i) ∧
        ∑ i ∈ S, cert S i = vq S) :
    IsExact (castGame vq) := by
  intro S hS
  obtain ⟨hc, he⟩ := h S hS
  exact ⟨_, mem_core_cast (cert S) hc, by simp only [xs, castGame]; exact_mod_cast he⟩

lemma zeroNormalized_cast {vq : Finset (Fin n) → ℚ} (h : ∀ i, vq {i} = 0) :
    ZeroNormalized (castGame vq) := by
  intro i; simp [castGame, h i]

lemma not_decomposable_cast {vq : Finset (Fin n) → ℚ}
    (h : ∀ N1 : Finset (Fin n), N1.Nonempty → N1ᶜ.Nonempty →
      ∃ S ∈ (univ : Finset (Finset (Fin n))), vq S ≠ vq (S ∩ N1) + vq (S ∩ N1ᶜ)) :
    ¬ Decomposable (castGame vq) := by
  rintro ⟨N1, h1, h2, hadd⟩
  obtain ⟨S, -, hS⟩ := h N1 h1 h2
  apply hS
  have := hadd S
  simp only [castGame] at this
  exact_mod_cast this

lemma envelope_exact_cast {k : ℕ} (hk : 0 < k) (G : Fin k → Fin n → ℚ) (τ : ℚ)
    (h : ∀ j, ∑ i, G j i = τ) : IsExact (castGame (envQ hk G)) := by
  rw [← envelope_cast]
  apply envelope_exact hk _ (τ := (τ : ℝ))
  intro j
  simp only [xs]
  exact_mod_cast h j

/-- A core inequality for an explicit coalition with known rational worth. -/
lemma core_fact {vq : Finset (Fin n) → ℚ} {x : Fin n → ℝ} (hx : x ∈ Core (castGame vq))
    (S : Finset (Fin n)) {q : ℚ} (h : vq S = q) : (q : ℝ) ≤ ∑ i ∈ S, x i := by
  have := hx.2 S; rwa [castGame_val h] at this

lemma core_eff {vq : Finset (Fin n) → ℚ} {x : Fin n → ℝ} (hx : x ∈ Core (castGame vq))
    {q : ℚ} (h : vq univ = q) : ∑ i, x i = (q : ℝ) := by
  have := hx.1; rwa [castGame_val h] at this

lemma isCut_cast {ψq : Fin n → ℚ} {L H : Finset (Fin n)}
    (h : L.Nonempty ∧ H.Nonempty ∧ H = Lᶜ ∧ ∀ i ∈ L, ∀ j ∈ H, ψq i < ψq j) :
    IsCut (fun i => (ψq i : ℝ)) L H :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi j hj => by simp only; exact_mod_cast h.2.2.2 i hi j hj⟩

lemma slack_cast {vq : Finset (Fin n) → ℚ} {ψq : Fin n → ℚ} {H : Finset (Fin n)}
    (h : vq H < ∑ i ∈ H, ψq i) : castGame vq H < xs (fun i => (ψq i : ℝ)) H := by
  simp only [castGame, xs]; exact_mod_cast h

lemma tight_cast {vq : Finset (Fin n) → ℚ} {ψq : Fin n → ℚ} {S : Finset (Fin n)}
    (h : ∑ i ∈ S, ψq i = vq S) : Tight (castGame vq) (fun i => (ψq i : ℝ)) S := by
  simp only [Tight, castGame, xs]; exact_mod_cast h

/-- Integer-valued games. -/
def IntegerValued (v : Finset (Fin n) → ℝ) : Prop := ∀ S, ∃ z : ℤ, v S = z

lemma integerValued_cast {vq : Finset (Fin n) → ℚ} (h : ∀ S, (vq S).den = 1) :
    IntegerValued (castGame vq) := by
  intro S
  refine ⟨(vq S).num, ?_⟩
  simp only [castGame]
  rw [← Rat.coe_int_num_of_den_eq_one (h S)]
  simp

/-- The staged hypothesis, level by level from an explicit list of levels. -/
lemma stagedHyp_of_levels {v : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} (levels : List ℝ)
    (h : ∀ μ ∈ levels, ∀ x ∈ Core v, (∀ i, ψ i < μ → x i = ψ i) →
      (∀ i, μ ≤ ψ i → μ ≤ x i) → ∀ i, ψ i = μ → x i = μ)
    (hl : ∀ i, ψ i ∈ levels) : StagedHyp v ψ := by
  rintro μ ⟨i0, rfl⟩
  exact h _ (hl i0)

lemma forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-- A core allocation with a slack cut does not have the exact partition property. -/
lemma not_exactPartition_of_slack {v : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ}
    {L H : Finset (Fin n)} (hcut : IsCut ψ L H) (hs : v H < xs ψ H) :
    ¬ ExactPartition v ψ := fun h => (ne_of_gt hs) (h L H hcut)

/-! ## The statements realized by the examples -/

/-- A slack cut of size `(m, h)` is realized: some integer-valued, indecomposable,
zero-normalized exact game on `Fin n` has a leximin core allocation with a slack cut of
size `(m, h)`. -/
def SlackCutRealized (m h : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) (L H : Finset (Fin n)),
    IsExact v ∧ ZeroNormalized v ∧ IntegerValued v ∧ ¬ Decomposable v ∧ IsLmin v ψ ∧
    IsCut ψ L H ∧ L.card = m ∧ H.card = h ∧ v H < xs ψ H

/-- A slack cut with two richer players `{f, g}` and a tight split of type `(p, q)`
is realized in some integer-valued zero-normalized exact game. -/
def TightSplitRealized (p q : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) (L P Q : Finset (Fin n)) (f g : Fin n),
    IsExact v ∧ ZeroNormalized v ∧ IntegerValued v ∧ IsLmin v ψ ∧ f ≠ g ∧
    IsCut ψ L {f, g} ∧ v {f, g} < xs ψ {f, g} ∧
    Disjoint P Q ∧ P ∪ Q = L ∧ P.card = p ∧ Q.card = q ∧
    Tight v ψ (insert f P) ∧ Tight v ψ (insert g Q)

end ExactGames

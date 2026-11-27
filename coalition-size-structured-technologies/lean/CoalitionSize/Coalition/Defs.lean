import CoalitionSize.FanoK3

/-!
# Coalition skeleton: definitions (frozen, no proofs)

The Fano institution `I_7` of `prop:fano` (note.tex l. 250–257) on its full real domain, the
paper's conditions on a rule (note.tex §2, l. 121–141), the group average of a rule
(P9 Lemma 5.2, note.tex l. 158–163), and the bridge to the 0/1 profiles of `FanoK3.lean`.

Resource `r : Fin 7` is the nonzero vector `r+1` of `𝔽₂³`; the seven activities are the Fano
lines `FanoK3.onLine l`, each with unit profit; five fully eligible owners with boxes `[0,1]^7`.
-/

namespace Coalition

open Finset

/-! ## The real institution -/

/-- A real report profile: `b i r` is owner `i`'s report of resource `r`. -/
abbrev RProfile := Fin 5 → Fin 7 → ℝ

/-- The report domain: every owner reports a vector in its box `[0,1]^7`. -/
def InBox (b : RProfile) : Prop := ∀ i r, 0 ≤ b i r ∧ b i r ≤ 1

/-- Aggregate report `b_S = Σ_{i ∈ S} b_i` of a coalition `S`. -/
def agg (b : RProfile) (S : Finset (Fin 5)) : Fin 7 → ℝ := fun r => ∑ i ∈ S, b i r

/-- Amount of resource `r` used by activity levels `x` (one level per Fano line): `(A x)_r`. -/
def load (x : Fin 7 → ℝ) (r : Fin 7) : ℝ := ∑ l, if FanoK3.onLine l r then x l else 0

/-- `x` is a feasible activity vector for capacities `c`: `x ≥ 0`, `A x ≤ c`. -/
def Feasible (c x : Fin 7 → ℝ) : Prop := (∀ l, 0 ≤ x l) ∧ ∀ r, load x r ≤ c r

/-- The Fano packing technology `F(c) = max {Σ_l x_l : x ≥ 0, A x ≤ c}` (unit profits).
For `c ≥ 0` the set is nonempty and bounded, and `sSup` is the maximum. -/
noncomputable def F (c : Fin 7 → ℝ) : ℝ :=
  sSup ((fun x : Fin 7 → ℝ => ∑ l, x l) '' {x | Feasible c x})

/-- A rule `y` (a map from profiles to payments) is nonnegative, covers every coalition, and has
factor `κ`, all on the box domain (note.tex l. 125–128). -/
structure RAdmissible (y : RProfile → Fin 5 → ℝ) (κ : ℝ) : Prop where
  nonneg : ∀ b, InBox b → ∀ i, 0 ≤ y b i
  cover : ∀ b, InBox b → ∀ S : Finset (Fin 5), F (agg b S) ≤ ∑ i ∈ S, y b i
  budget : ∀ b, InBox b → ∑ i, y b i ≤ κ * F (agg b univ)

/-- `s`-destruction-proofness (note.tex l. 128–132): for every coalition `S` with `|S| ≤ s` and
withdrawals `0 ≤ δ_i ≤ b_i` (`δ_i = 0` outside `S`), `y_S(b - δ) ≤ y_S(b)`. -/
def DP (s : ℕ) (y : RProfile → Fin 5 → ℝ) : Prop :=
  ∀ (b δ : RProfile) (S : Finset (Fin 5)), InBox b → S.card ≤ s →
    (∀ i r, 0 ≤ δ i r ∧ δ i r ≤ b i r) → (∀ i, i ∉ S → ∀ r, δ i r = 0) →
    ∑ i ∈ S, y (b - δ) i ≤ ∑ i ∈ S, y b i

/-- `s`-withholding-proofness (note.tex l. 133): as `DP s`, with `y_S(b-δ) + F(δ_S) ≤ y_S(b)`. -/
def WP (s : ℕ) (y : RProfile → Fin 5 → ℝ) : Prop :=
  ∀ (b δ : RProfile) (S : Finset (Fin 5)), InBox b → S.card ≤ s →
    (∀ i r, 0 ≤ δ i r ∧ δ i r ≤ b i r) → (∀ i, i ∉ S → ∀ r, δ i r = 0) →
    ∑ i ∈ S, y (b - δ) i + F (agg δ S) ≤ ∑ i ∈ S, y b i

/-! ## Symmetrisation (P9 Lemma 5.2) -/

/-- The collineations of the Fano plane (= `GL(3,2)`, 168 elements) as a finset of
permutations of the seven resources. -/
def collSet : Finset (Equiv.Perm (Fin 7)) := univ.filter FanoK3.IsColl

/-- The relabelling group `GL(3,2) × S₅`, as a finset of pairs. -/
def symGroup : Finset (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5)) := collSet ×ˢ univ

/-- Relabel resources by `g` and owners by `σ` (the real analogue of `FanoK3.act`):
owner `j` of the new profile reports `g(b_{σ j})`. -/
def ract (g : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 5)) (b : RProfile) : RProfile :=
  fun j r => b (σ j) (g.symm r)

/-- The group average of a rule: `ȳ_i(b) = |G|⁻¹ Σ_{(g,σ) ∈ G} y_{σ⁻¹ i}(act(g,σ) b)`. -/
noncomputable def symAvg (y : RProfile → Fin 5 → ℝ) : RProfile → Fin 5 → ℝ :=
  fun b i => (symGroup.card : ℝ)⁻¹ * ∑ p ∈ symGroup, y (ract p.1 p.2 b) (p.2.symm i)

/-! ## 0/1 profiles -/

/-- A 0/1 profile of `FanoK3.lean` as a real profile. -/
def embed (P : FanoK3.Profile) : RProfile := fun i r => if P i r then 1 else 0

/-- `s`-destruction-proofness restricted to 0/1 profiles: lowering the reports of the owners of
a coalition `C` with `|C| ≤ s` to subsets does not raise the total payment of `C`. -/
def BoolDP (s : ℕ) (y : FanoK3.Profile → Fin 5 → ℝ) : Prop :=
  ∀ (P Q : FanoK3.Profile) (C : Finset (Fin 5)), C.card ≤ s →
    (∀ i r, Q i r = true → P i r = true) → (∀ i, i ∉ C → Q i = P i) →
    ∑ i ∈ C, y Q i ≤ ∑ i ∈ C, y P i

end Coalition

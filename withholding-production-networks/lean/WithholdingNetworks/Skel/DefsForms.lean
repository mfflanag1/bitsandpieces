import WithholdingNetworks.GrandMarginal

/-!
# Definitions: Theorem 4.1 (`prod:upper`), the rule with `K` linear forms

Manuscript `paper/manuscript.tex`, Section 4.1 (l. 787–906; line numbers as in `STATEMENTS.md`).
Definitions only; the existing `GrandMarginal.lean` supplies `dot`, `Tech`, `F`, `agg`,
`Nonneg`.

* `Forms d` is a family `w : Fin K → (Fin d → ℝ)` of `K ≥ 1` nonnegative forms; the index
  order is the report-independent priority order (l. 789–791).
* `Fm φ x = min_k w_k · x` (it is `F` of the underlying `Tech`).
* Owners are any finite type `ι`, `n = |ι|`. A *present set* `P ⊆ ι` is the set of owners
  with `B_i = 1`; it has probability `wt univ P q = q^(n-|P|) (1-q)^|P|`
  (`P(B_i = 0) = q`).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An ordered family of `K ≥ 1` nonnegative linear forms on `ℝ^d`. -/
structure Forms (d : ℕ) where
  K : ℕ
  w : Fin K → Fin d → ℝ
  pos : 0 < K
  nonneg : ∀ k e, 0 ≤ w k e

/-- The underlying min-linear technology, `V = {w_k}`. -/
noncomputable def Forms.toTech (φ : Forms d) : Tech d where
  V := univ.image φ.w
  ne := ⟨φ.w ⟨0, φ.pos⟩, mem_image_of_mem _ (mem_univ _)⟩
  nonneg := by
    intro w hw e
    obtain ⟨k, -, rfl⟩ := mem_image.1 hw
    exact φ.nonneg k e

/-- `F(x) = min_{k} w_k · x`. -/
noncomputable def Fm (φ : Forms d) (x : Fin d → ℝ) : ℝ := F φ.toTech x

lemma Forms.exists_argmin (φ : Forms d) (x : Fin d → ℝ) :
    (univ.filter (fun k : Fin φ.K => dot (φ.w k) x = Fm φ x)).Nonempty := by
  obtain ⟨w, hw, h⟩ := exists_F_eq φ.toTech x
  obtain ⟨k, -, rfl⟩ := mem_image.1 hw
  exact ⟨k, mem_filter.2 ⟨mem_univ _, by rw [Fm, h]⟩⟩

/-- The first minimiser (in the priority order) of `k ↦ w_k · x`. -/
noncomputable def firstArgmin (φ : Forms d) (x : Fin d → ℝ) : Fin φ.K :=
  (univ.filter (fun k : Fin φ.K => dot (φ.w k) x = Fm φ x)).min' (φ.exists_argmin x)

/-- Aggregate of a set of owners, `b_S = Σ_{i∈S} b_i`. -/
def aggS (b : ι → Fin d → ℝ) (S : Finset ι) : Fin d → ℝ := ∑ i ∈ S, b i

/-- Grand production `T = F(C)`. -/
noncomputable def Tg (φ : Forms d) (b : ι → Fin d → ℝ) : ℝ := Fm φ (agg b)

/-- Capped contribution `a_i(w_k, b) = min{w_k · b_i, T}`. -/
noncomputable def capC (φ : Forms d) (b : ι → Fin d → ℝ) (k : Fin φ.K) (i : ι) : ℝ :=
  min (dot (φ.w k) (b i)) (Tg φ b)

/-- The form selected when the present set is `P`: the first minimiser of
`Σ_{h∈P} w · b_h = w · b_P` (the uncapped objective of the present owners). -/
noncomputable def Wsel (φ : Forms d) (b : ι → Fin d → ℝ) (P : Finset ι) : Fin φ.K :=
  firstArgmin φ (aggS b P)

/-- Probability weight of the present set `S ⊆ s` when every owner of `s` is deleted
independently with probability `q`: `q^(|s|-|S|) (1-q)^|S|`. -/
def wt (s S : Finset ι) (q : ℝ) : ℝ := q ^ (s.card - S.card) * (1 - q) ^ S.card

/-- `p_i^q = E[a_i(W,b) | B_i = 0]` (eq. `prod:p`). -/
noncomputable def pq (φ : Forms d) (b : ι → Fin d → ℝ) (i : ι) (q : ℝ) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset, wt (univ.erase i) S q * capC φ b (Wsel φ b S) i

/-- `m_i^q = E_{B_{-i}}[F(b_i + Σ_{h≠i} B_h b_h) - F(Σ_{h≠i} B_h b_h)]` (eq. `prod:hybrid`). -/
noncomputable def mq (φ : Forms d) (b : ι → Fin d → ℝ) (i : ι) (q : ℝ) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset,
    wt (univ.erase i) S q * (Fm φ (aggS b S + b i) - Fm φ (aggS b S))

/-- `r_i^q = q p_i^q + (1-q) m_i^q` (eq. `prod:hybrid`). -/
noncomputable def rq (φ : Forms d) (b : ι → Fin d → ℝ) (i : ι) (q : ℝ) : ℝ :=
  q * pq φ b i q + (1 - q) * mq φ b i q

/-- The payment (eq. `prod:payment`): `y_i(b) = j ∫_0^{1/j} r_i^q(b) dq`. -/
noncomputable def yForms (φ : Forms d) (j : ℕ) (b : ι → Fin d → ℝ) (i : ι) : ℝ :=
  (j : ℝ) * ∫ q in (0 : ℝ)..(1 / (j : ℝ)), rq φ b i q

/-- `z_i^q = E a_i(W,b)` (eq. `prod:p`). -/
noncomputable def zq (φ : Forms d) (b : ι → Fin d → ℝ) (i : ι) (q : ℝ) : ℝ :=
  ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * capC φ b (Wsel φ b P) i

/-- `g(q) = E F(Σ_i B_i b_i)` (proof of Theorem 4.1, budget identity). -/
noncomputable def gq (φ : Forms d) (b : ι → Fin d → ℝ) (q : ℝ) : ℝ :=
  ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * Fm φ (aggS b P)

/-- `α_j = log(j³/(j²+j-1))` (eq. `prod:constant`). -/
noncomputable def alphaJ (j : ℕ) : ℝ := Real.log ((j : ℝ) ^ 3 / ((j : ℝ) ^ 2 + j - 1))

/-- `κ_j(K) = j + (log K + 2 log j + 1)/α_j` (eq. `prod:constant`). -/
noncomputable def kappaJ (j K : ℕ) : ℝ :=
  j + (Real.log K + 2 * Real.log j + 1) / alphaJ j

/-- Section 4: a rule `y` on the unbounded domain (nonnegative bundles) is *admissible*
for the technology `G` if it is nonnegative, covers every coalition (eq. `coverage`), and is
destruction-proof for single owners (`y_i(a, b_{-i}) ≤ y_i(b)` for `0 ≤ a ≤ b_i`). -/
structure AdmissibleU (G : (Fin d → ℝ) → ℝ) (y : (ι → Fin d → ℝ) → ι → ℝ) : Prop where
  nonneg : ∀ b, Nonneg b → ∀ i, 0 ≤ y b i
  cover : ∀ b, Nonneg b → ∀ S : Finset ι, G (aggS b S) ≤ ∑ i ∈ S, y b i
  dp : ∀ b, Nonneg b → ∀ (i : ι) (a : Fin d → ℝ), (∀ e, 0 ≤ a e) → (∀ e, a e ≤ b i e) →
    y (Function.update b i a) i ≤ y b i

/-- Factor `κ` (eq. `funding`): `y_N(b) ≤ κ F(C)` at every profile of the domain. -/
def FactorU (G : (Fin d → ℝ) → ℝ) (y : (ι → Fin d → ℝ) → ι → ℝ) (κ : ℝ) : Prop :=
  ∀ b, Nonneg b → ∑ i, y b i ≤ κ * G (agg b)

end Withholding.Skel

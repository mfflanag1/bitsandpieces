import Mathlib

/-!
# Definitions: Lemma 4.7 (`lem:weighted-hierarchy`), Table 2 and the averaging device
shared with Appendix E

Manuscript l. 1112–1150 (statement), l. 1897–1966 (proof), l. 958–977 (Table 2),
l. 2238–2253 (numerics).

* Single-resource domains: every owner `o : O` reports a nonnegative scalar `b o` of its own
  resource. `AdmissibleS wv y`: nonnegative, covers every coalition for the worth function
  `wv`, destruction-proof for single owners. `FactorS wv y κ`: `y_N ≤ κ wv(b, N)`.
* `leoS`: the Leontief technology on `k` resources with `m` owners of each resource;
  owner `(j, o)` holds resource `j`.
* Configurations `H : Cfg k m = Fin k → Finset (Fin m)`: `H j` is the set of *high* owners of
  resource `j` (report `m`); the others are *low* (report `1`). Resource `j` has type `|H j|`.
* `mu H = Π_j piW(H j)` with `piW s = p_{|s|} / C(m,|s|)` (zero if `|s| > d0`): the types
  are independent with the truncated Poisson law `p`, and given its type the set of high owners
  of a resource is uniform. (The paper averages over histograms of a symmetrised rule; this
  configuration average is the same device without symmetrising, see STATEMENTS.md.)
-/

namespace Withholding.Skel

open Finset

/-! ## Single-resource institutions -/

section SingleResource

variable {O : Type*} [Fintype O] [DecidableEq O]

/-- Admissible rule on a single-resource domain (reports `b o ≥ 0`). -/
structure AdmissibleS (wv : (O → ℝ) → Finset O → ℝ) (y : (O → ℝ) → O → ℝ) : Prop where
  nonneg : ∀ b, (∀ o, 0 ≤ b o) → ∀ o, 0 ≤ y b o
  cover : ∀ b, (∀ o, 0 ≤ b o) → ∀ S : Finset O, wv b S ≤ ∑ o ∈ S, y b o
  dp : ∀ b, (∀ o, 0 ≤ b o) → ∀ (o : O) (a : ℝ), 0 ≤ a → a ≤ b o →
    y (Function.update b o a) o ≤ y b o

/-- Factor `κ`: `y_N(b) ≤ κ · wv(b, N)` at every profile of the domain. -/
def FactorS (wv : (O → ℝ) → Finset O → ℝ) (y : (O → ℝ) → O → ℝ) (κ : ℝ) : Prop :=
  ∀ b, (∀ o, 0 ≤ b o) → ∑ o, y b o ≤ κ * wv b univ

end SingleResource

/-- The Leontief technology on `k` resources with `m` single-resource owners per resource:
coalition `S` produces `min_j Σ_{(j,o) ∈ S} b(j,o)`. -/
noncomputable def leoS {k m : ℕ} [NeZero k] (b : Fin k × Fin m → ℝ) (S : Finset (Fin k × Fin m)) :
    ℝ :=
  univ.inf' univ_nonempty (fun j : Fin k => ∑ o ∈ S.filter (fun o => o.1 = j), b o)

/-! ## Parameters of Lemma 4.7 -/

/-- `A = (d0+1) m - d0²`. -/
def Aval (d0 m : ℕ) : ℝ := ((d0 : ℝ) + 1) * m - (d0 : ℝ) ^ 2

/-- `Z = Σ_{h ≤ d0} λ^h / h!`. -/
noncomputable def Zsum (d0 : ℕ) (lam : ℝ) : ℝ := ∑ h ∈ range (d0 + 1), lam ^ h / (h.factorial : ℝ)

/-- `p_h = λ^h / (h! Z)`. -/
noncomputable def ph (d0 : ℕ) (lam : ℝ) (h : ℕ) : ℝ := lam ^ h / (h.factorial : ℝ) / Zsum d0 lam

/-- `𝒯 = m + (m-1) Σ_{r=1}^{d0} (Σ_{h=r}^{d0} p_h)^k` (eq. `eq:weighted-bound`). -/
noncomputable def Tcal (d0 m k : ℕ) (lam : ℝ) : ℝ :=
  m + ((m : ℝ) - 1) * ∑ r ∈ Icc 1 d0, (∑ h ∈ Icc r d0, ph d0 lam h) ^ k

/-! ## Configurations and the averaging weights -/

/-- A configuration: `H j` is the set of high owners of resource `j`. -/
abbrev Cfg (k m : ℕ) := Fin k → Finset (Fin m)

/-- Weight of the high set `s` of one resource: `p_{|s|} / C(m, |s|)` if `|s| ≤ d0`, else `0`. -/
noncomputable def piW (d0 m : ℕ) (lam : ℝ) (s : Finset (Fin m)) : ℝ :=
  if s.card ≤ d0 then ph d0 lam s.card / ((m.choose s.card : ℕ) : ℝ) else 0

/-- `μ(H) = Π_j piW(H j)`. -/
noncomputable def mu {k : ℕ} (d0 m : ℕ) (lam : ℝ) (H : Cfg k m) : ℝ := ∏ j, piW d0 m lam (H j)

/-- Expectation under `μ`. -/
noncomputable def Ex {k : ℕ} (d0 m : ℕ) (lam : ℝ) (f : Cfg k m → ℝ) : ℝ :=
  ∑ H : Cfg k m, mu d0 m lam H * f H

/-- Total payment to the low owners of resource `j` (`x` is the payment array). -/
def lowS {m : ℕ} (x : Fin m → ℝ) (s : Finset (Fin m)) : ℝ := ∑ o ∈ univ \ s, x o

/-- Total payment to the high owners of resource `j`. -/
def highS {m : ℕ} (x : Fin m → ℝ) (s : Finset (Fin m)) : ℝ := ∑ o ∈ s, x o

/-- The smallest type `min_j |H j|`. -/
def minType {k m : ℕ} [NeZero k] (H : Cfg k m) : ℕ := univ.inf' univ_nonempty (fun j => (H j).card)

/-- `T(H) = m + (m-1) min_j |H j|`, grand production at the profile of `H`. -/
noncomputable def Tv {k m : ℕ} [NeZero k] (H : Cfg k m) : ℝ := m + ((m : ℝ) - 1) * (minType H : ℝ)

/-- Insert owner `o` into the high set of resource `j` (owner `(j,o)` raises its report). -/
def raise {k m : ℕ} (H : Cfg k m) (j : Fin k) (o : Fin m) : Cfg k m :=
  Function.update H j (insert o (H j))

/-- The profile of a configuration for the Leontief institution: high owners report `m`, low
owners report `1`. -/
def cfgProf {k m : ℕ} (H : Cfg k m) : Fin k × Fin m → ℝ :=
  fun o => if o.2 ∈ H o.1 then (m : ℝ) else 1

/-! ## Exact certificate arithmetic for Table 2 (natural numbers, kernel-checkable) -/

/-- `Σ_{h<n} λ^h · d0!/h!` computed by recursion (kernel friendly). -/
def headN (d0 lam : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => headN d0 lam n + lam ^ n * (d0.factorial / n.factorial)

/-- The Table 2 certificate check for the Leontief institution with `k` resources and
`m = d0 g` owners per resource at `α = 1/g` (so `λ = A g`): with `Zn = Z · d0!`,
`n1 ≤ k p_0`, `nb ≤ k (p_0 + p_1)`, and the value `v = vnum/vden` satisfies
`v (1 + 1/g) U ≤ A` for `U = m + (m-1)(c^{n1} + (d0-1) c^{nb})`, `c = 36788/100000`. -/
def certOK (d0 g k n1 nb vnum vden : ℕ) : Bool :=
  let m := d0 * g
  let A := (d0 + 1) * m - d0 ^ 2
  let lam := A * g
  let Zn := headN d0 lam (d0 + 1)
  let L1 := headN d0 lam 1
  let L2 := headN d0 lam 2
  let Uden := 100000 ^ nb
  let Unum := m * Uden + (m - 1) * (36788 ^ n1 * 100000 ^ (nb - n1) + (d0 - 1) * 36788 ^ nb)
  decide (1 ≤ d0) && decide (2 ≤ g) && decide (2 ≤ k) && decide (n1 ≤ nb) && decide (0 < vden) &&
  decide (n1 * Zn ≤ k * L1) && decide (nb * Zn ≤ k * L2) &&
  decide (vnum * (g + 1) * Unum ≤ A * g * vden * Uden)

end Withholding.Skel

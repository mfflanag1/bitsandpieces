import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.Basic
/-!
# Pilot: definitions for Appendix B, Lemma B.1 (`lem:network`) (no proofs)

* Part (a) is about one player with possible purchases `X` and possible sales `Y`
  (disjoint finite sets of trades). Its valuation `u(B, S)` is turned into the set
  function `g(Z) = u(Z ∩ X, Y \ Z)` on `Z ⊆ E = X ∪ Y`, and the claim is that `g` is
  M♮-concave, i.e. satisfies (`eq:exchange`), also after reversing all trades
  (`Z ↦ g(E \ Z)`).
* Part (b) is about the trading network of a path market with sectors
  `0, …, n+1` (so `K = n + 2 ≥ 2` sectors) and edges `s : Fin (n+1)` joining sectors
  `s.castSucc` and `s.succ`.

This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Pilot.Net

open Finset

section Exchange

variable {α : Type*} [DecidableEq α]

/-- The exchange inequality (`eq:exchange`) at `(Z₁, Z₂, i)`:
`g Z₁ + g Z₂ ≤ max {g(Z₁-i) + g(Z₂+i), max_(j ∈ Z₂\Z₁) (g(Z₁-i+j) + g(Z₂+i-j))}`,
written as a disjunction (an empty inner maximum is never attained). -/
def ExchangeAt (g : Finset α → ℚ) (Z₁ Z₂ : Finset α) (i : α) : Prop :=
  g Z₁ + g Z₂ ≤ g (Z₁.erase i) + g (insert i Z₂) ∨
    ∃ j ∈ Z₂ \ Z₁, g Z₁ + g Z₂ ≤ g (insert j (Z₁.erase i)) + g (insert i (Z₂.erase j))

/-- M♮-concavity on the subsets of `E`: (`eq:exchange`) for all `Z₁, Z₂ ⊆ E` and
`i ∈ Z₁ \ Z₂`. -/
def MNatConcave (E : Finset α) (g : Finset α → ℚ) : Prop :=
  ∀ Z₁ ⊆ E, ∀ Z₂ ⊆ E, ∀ i ∈ Z₁ \ Z₂, ExchangeAt g Z₁ Z₂ i

/-- `max_(x ∈ B) c x`, with the convention that a maximum over the empty set is `0`. -/
def maxOr0 (B : Finset α) (c : α → ℚ) : ℚ :=
  if h : B.Nonempty then B.sup' h c else 0

/-- `g(Z) = u(Z ∩ X, Y \ Z)`: `Z` records the purchases and the sales not made. -/
def gOf (X Y : Finset α) (u : Finset α → Finset α → ℚ) (Z : Finset α) : ℚ :=
  u (Z ∩ X) (Y \ Z)

/-- Penalised valuation of a sector-1 player: `u(S) = -P max(|S| - 1, 0)`. -/
def uFirst (P : ℚ) (S : Finset α) : ℚ := -P * max ((S.card : ℚ) - 1) 0

/-- Penalised valuation of a sector-`K` player: `u(B) = -P|B| + max_(x∈B) (P + w_x)`. -/
def uLast (P : ℚ) (w : α → ℚ) (B : Finset α) : ℚ :=
  -P * (B.card : ℚ) + maxOr0 B (fun x => P + w x)

/-- Penalised valuation of an interior player:
`u(B,S) = -P(|B| + |S|) + [S ≠ ∅] max_(x∈B) (2P + w_x)`. -/
def uInterior (P : ℚ) (w : α → ℚ) (B S : Finset α) : ℚ :=
  -P * ((B.card : ℚ) + (S.card : ℚ)) + if S.Nonempty then maxOr0 B (fun x => 2 * P + w x) else 0

/-- The function `h = f·a` of the proof of `lem:network`(a): `f(Z) = 1` if `Y ⊄ Z` and
`0` otherwise, `a(Z) = max_(x ∈ Z ∩ X) c_x`. -/
def fa (X Y : Finset α) (c : α → ℚ) (Z : Finset α) : ℚ :=
  (if Y ⊆ Z then 0 else 1) * maxOr0 (Z ∩ X) c

end Exchange

section Path

/-- A market on the path with sectors `0, …, n+1`; edge `s` joins sectors `s.castSucc`
and `s.succ` and carries the nonnegative matrix `A s`. -/
structure PathMarket (n : ℕ) (J : Type*) where
  A : Fin (n + 1) → J → J → ℚ
  nonneg : ∀ s i j, 0 ≤ A s i j

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

/-- Players `(sector, label)`. -/
abbrev PPlayer (n : ℕ) (J : Type*) := Fin (n + 2) × J
/-- Teams: one label per sector. -/
abbrev PTeam (n : ℕ) (J : Type*) := Fin (n + 2) → J

/-- Worth of a team: `w(t) = Σ_s A_s(t_s, t_(s+1))`. -/
def PathMarket.worth (M : PathMarket n J) (t : PTeam n J) : ℚ :=
  ∑ s : Fin (n + 1), M.A s (t s.castSucc) (t s.succ)

/-- The players of a team. -/
def pmembers (t : PTeam n J) : Finset (PPlayer n J) := univ.image fun k => (k, t k)

/-- A matching: distinct teams differ in every sector. -/
def PIsMatching (P : Finset (PTeam n J)) : Prop :=
  ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → ∀ k, t k ≠ t' k

open Classical in
/-- Matchings all of whose teams lie in `S`. -/
noncomputable def pmatchingsIn (S : Finset (PPlayer n J)) : Finset (Finset (PTeam n J)) :=
  (univ : Finset (PTeam n J)).powerset.filter fun P => PIsMatching P ∧ ∀ t ∈ P, pmembers t ⊆ S

lemma empty_mem_pmatchingsIn (S : Finset (PPlayer n J)) : ∅ ∈ pmatchingsIn S := by
  classical
  simp [pmatchingsIn, PIsMatching]

/-- Coalition worth `v(S)`: the largest worth of a matching inside `S`. -/
noncomputable def PathMarket.v (M : PathMarket n J) (S : Finset (PPlayer n J)) : ℚ :=
  (pmatchingsIn S).sup' ⟨∅, empty_mem_pmatchingsIn S⟩ fun P => ∑ t ∈ P, M.worth t

/-- A trade `(s, i, j)`: the player `(s.castSucc, i)` sells to `(s.succ, j)`. -/
abbrev Trade (n : ℕ) (J : Type*) := Fin (n + 1) × J × J

/-- The seller of a trade. -/
def Trade.seller (x : Trade n J) : PPlayer n J := (x.1.castSucc, x.2.1)
/-- The buyer of a trade. -/
def Trade.buyer (x : Trade n J) : PPlayer n J := (x.1.succ, x.2.2)

/-- The pair value of a trade, credited to the buyer. -/
def PathMarket.value (M : PathMarket n J) (x : Trade n J) : ℚ := M.A x.1 x.2.1 x.2.2

/-- The trades of `Ψ` in which `p` buys. -/
def buys (Ψ : Finset (Trade n J)) (p : PPlayer n J) : Finset (Trade n J) :=
  Ψ.filter fun x => x.buyer = p
/-- The trades of `Ψ` in which `p` sells. -/
def sells (Ψ : Finset (Trade n J)) (p : PPlayer n J) : Finset (Trade n J) :=
  Ψ.filter fun x => x.seller = p

/-- The penalised valuation of player `p` at the set of trades `Ψ`. -/
def PathMarket.u (M : PathMarket n J) (P : ℚ) (p : PPlayer n J) (Ψ : Finset (Trade n J)) : ℚ :=
  if p.1 = 0 then uFirst P (sells Ψ p)
  else if p.1 = Fin.last (n + 1) then uLast P M.value (buys Ψ p)
  else uInterior P M.value (buys Ψ p) (sells Ψ p)

/-- `p` is on an allowed set of trades: sector 1 sells at most one unit, sector `K` buys at
most one unit, an interior player does not trade or buys exactly one and sells exactly one. -/
def Allowed (Ψ : Finset (Trade n J)) (p : PPlayer n J) : Prop :=
  if p.1 = 0 then (sells Ψ p).card ≤ 1
  else if p.1 = Fin.last (n + 1) then (buys Ψ p).card ≤ 1
  else ((buys Ψ p).card = 0 ∧ (sells Ψ p).card = 0) ∨ ((buys Ψ p).card = 1 ∧ (sells Ψ p).card = 1)

/-- The largest pair value of a purchase of `p` (`0` for sector 1). -/
def PathMarket.best (M : PathMarket n J) (p : PPlayer n J) : ℚ :=
  maxOr0 (univ.filter fun x : Trade n J => x.buyer = p) M.value

/-- `W`: the sum over all players of their largest pair value of a purchase. -/
def PathMarket.W (M : PathMarket n J) : ℚ := ∑ p, M.best p

/-- The total value of a set of trades: the sum of all players' valuations. -/
def PathMarket.totalValue (M : PathMarket n J) (P : ℚ) (Ψ : Finset (Trade n J)) : ℚ :=
  ∑ p, M.u P p Ψ

/-- The trades among players of `C`. -/
def tradesIn (C : Finset (PPlayer n J)) : Finset (Trade n J) :=
  univ.filter fun x => x.seller ∈ C ∧ x.buyer ∈ C

/-- The trades along a team. -/
def teamTrades (t : PTeam n J) : Finset (Trade n J) :=
  univ.image fun s : Fin (n + 1) => (s, t s.castSucc, t s.succ)

/-- The teams all of whose trades lie in `Ψ` (the chains of `Ψ`). -/
def teamsOf (Ψ : Finset (Trade n J)) : Finset (PTeam n J) :=
  univ.filter fun t => ∀ s : Fin (n + 1), (s, t s.castSucc, t s.succ) ∈ Ψ

end Path

end TriMarket.Pilot.Net


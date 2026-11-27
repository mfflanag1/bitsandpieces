import CarrierThreshold.Carrier

/-!
# Null padding (note.md §3 "Higher dimensions", §4 Assembly)

A game `w` on `Fin m` is extended to `Fin n` (`m ≤ n`) by null players `m, …, n-1`:
`padGame h w T = w (restr h T)`, where `restr h T` is the set of old players in `T`
(old player `i` is `Fin.castLE h i`).  `padAlloc` extends an allocation by zeros and
`padSet` maps a coalition of old players into `Fin n`.

Definitions only; no proofs.
-/

namespace CarrierSkel

open Finset

/-- Old players (in `Fin m`) of a coalition of `Fin n`. -/
def restr {m n : ℕ} (h : m ≤ n) (T : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun i => Fin.castLE h i ∈ T

/-- Null-player extension of a game. -/
def padGame {m n : ℕ} (h : m ≤ n) (w : Finset (Fin m) → ℝ) (T : Finset (Fin n)) : ℝ :=
  w (restr h T)

/-- Extension of an allocation by zeros. -/
def padAlloc {m n : ℕ} (x : Fin m → ℝ) (j : Fin n) : ℝ :=
  if hj : j.val < m then x ⟨j.val, hj⟩ else 0

/-- A coalition of old players, as a coalition of `Fin n`. -/
def padSet {m n : ℕ} (h : m ≤ n) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.map (Fin.castLEEmb h)

end CarrierSkel

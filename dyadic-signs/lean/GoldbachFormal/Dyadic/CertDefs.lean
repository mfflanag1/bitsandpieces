/-!
# Certificate format and checker (core Lean only, no Mathlib)

This file is deliberately Mathlib-free so that the generated certificate files, which import only
this file, load quickly and are checked by kernel reduction (`decide +kernel`).

A certificate for the exponent `k` consists of

* `rows`: triples `⟨x, V, D⟩` with `x` odd, `x < 2 ^ k` and `x * (2 ^ k - x) = D * (V * V)`;
* `combos`: pairs `(p, idxs)`, where `idxs` indexes the fact list `7 :: 15 :: rows.map D`, and
  folding `sqxor` over the indexed facts, starting from `1`, gives `p * 3 ^ bexp p`.

The soundness theorem is `DyadicSign.Cert.sound` in `Dyadic/CertSound.lean`.
-/

namespace DyadicSign

/-- `b(p) = 1` iff `p ≡ 3, 5 (mod 8)`. -/
def bexp (p : Nat) : Nat := if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0

/-- One reflection row: `x + (2^k - x) = 2^k` with `x * (2^k - x) = D * V^2`. -/
structure Row where
  x : Nat
  V : Nat
  D : Nat

/-- The row check at exponent `k`. -/
def Row.ok (k : Nat) (r : Row) : Bool :=
  r.x % 2 == 1 && r.x < 2 ^ k && r.x * (2 ^ k - r.x) == r.D * (r.V * r.V)

/-- Square-class product: `a * b / gcd(a, b)^2`. On squarefree inputs this is the symmetric
difference of the prime supports. -/
def sqxor (a b : Nat) : Nat := a * b / (Nat.gcd a b * Nat.gcd a b)

/-- Fold `sqxor` over the facts indexed by `idxs`, starting from `1`.
Out-of-range indices contribute `1`. -/
def evalCombo (F : List Nat) (idxs : List Nat) : Nat :=
  idxs.foldl (fun acc i => sqxor acc (F.getD i 1)) 1

/-- The odd primes `5 ≤ p ≤ 83`. -/
def targets : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

structure Cert where
  k : Nat
  rows : List Row
  combos : List (Nat × List Nat)

/-- Facts available at every `k ≥ 3`: `h 7 = 1`, `h 15 = 1` (uniform core), then the rows. -/
def Cert.facts (c : Cert) : List Nat := 7 :: 15 :: c.rows.map Row.D

/-- The certificate check for a list `ts` of target primes. -/
def Cert.okFor (ts : List Nat) (c : Cert) : Bool :=
  3 ≤ c.k && c.rows.all (Row.ok c.k) &&
    c.combos.all (fun pc => evalCombo c.facts pc.2 == pc.1 * 3 ^ bexp pc.1) &&
    ts.all (fun p => c.combos.any (fun pc => pc.1 == p))

/-- The certificate check for all targets `5 ≤ p ≤ 83`. -/
def Cert.ok (c : Cert) : Bool := c.okFor targets

end DyadicSign

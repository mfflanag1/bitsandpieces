# Semiprime Fermat pseudoprimes: what Lean checks

Lean 4.32.1, Mathlib v4.32.1 (commit `520045ab14e26149ee970e2e617ca04b09bde5d6`). No priority or novelty claim is made here.

The five files under `GoldbachFormal/SemiprimeFermat/` contain the proofs. `Audit.lean` prints the statements and their axioms.

## The counted set

`SemiprimeFermat.exceptional B X` (`GoldbachFormal/SemiprimeFermat/Finite.lean:17`) is the finite set of `n` with `1 ≤ n ≤ X`, `Nat.FermatPsp n B`, and `n = p*q` for some primes `p, q`.

Mathlib's `Nat.FermatPsp n b` is `n ∣ b^(n-1) - 1 ∧ ¬ n.Prime ∧ 1 < n`, with subtraction in ℕ. For `n = p*q` the last two parts hold automatically. `Audit.lean` proves (`ReviewAudit13.mem_exceptional_iff`) that for every base `B ≥ 1`

    n ∈ exceptional B X  ↔  n ≤ X ∧ (∃ p q, p.Prime ∧ q.Prime ∧ n = p*q) ∧ B^(n-1) ≡ 1 [MOD n].

Each integer is counted once. `p = q` is allowed, so prime squares are counted (`4 ∈ exceptional 5 4`). Even semiprimes are counted (`6 ∈ exceptional 7 6`). No coprimality or `B < n` condition is imposed; coprimality follows from the congruence. Write `E_B(X)` for the cardinality and `L = Nat.clog 2 B = ⌈log₂ B⌉`.

## Statement ↔ source

Source: Theorem 1 and Corollary 2 of `../paper/semiprime_fermat.pdf`.

| Lean declaration (file:line) | Hypotheses | Conclusion | Source |
|---|---|---|---|
| `exceptional` (`Finite.lean:17`) | — | the set above | Thm 1 (set) |
| `exceptional_card_le` (`Bound.lean:12`) | `2 ≤ B`, `0 < G`; every `X` | `E_B(X) ≤ ⌊√X⌋ + Σ_{g=1}^{G} C(gL,2) + X(1+log X)/G` | Thm 1 |
| `exceptional_card_fixed` (`Main.lean:14`) | `2 ≤ B`, `4 ≤ X` | `E_B(X) ≤ X^{3/4}(3 + L² + 2 log X)` | Cor 2 |
| `exceptional_card_uniform` (`Main.lean:20`) | `2 ≤ B ≤ X`, `4 ≤ X` | `E_B(X) ≤ 10·X^{3/4}(1 + (log X)²)` | Cor 2 |
| `exceptional_isBigO_fixed` (`Main.lean:30`) | fixed `B ≥ 2` | `E_B(X) = O(X^{3/4}(1 + log X))` as `X → ∞` | Cor 2 |
| `exceptional_isBigO_varying` (`Main.lean:48`) | `B : ℕ → ℕ`, eventually `2 ≤ B X ≤ X` | `E_{B(X)}(X) = O(X^{3/4}(1 + (log X)²))` | Cor 2 |

`log` is `Real.log` (natural logarithm). `⌊√X⌋` is `Nat.sqrt X`. `X^{3/4}` is the real power `(X:ℝ)^(3/4:ℝ)`. The Lean form of (3) is slightly more general than the source text, which assumes `X ≥ 4` and `B ≤ X`.

## Scope limits

- `2 ≤ B` is needed. At `B = 1` every semiprime passes (`15 ∈ exceptional 1 15`), and at `B = 0` the truncated subtraction makes the predicate true for every composite.
- The explicit bounds need `X ≥ 4`; the constant-10 bound also needs `B ≤ X`.
- The two `=O[atTop]` statements do not expose a constant. The explicit constants are in `exceptional_card_fixed` and `exceptional_card_uniform`.
- These are asymptotic savings. `10·X^{3/4}(1+(log X)²)` exceeds the trivial bound `X` for `X` up to about `10^16`; the base-2 form of `exceptional_card_fixed` drops below `X` near `X = 10^6`.

## Not formalized and not claimed

- The converse direction of Lemma 1 of the note (only "both primes divide `B^g − 1`" is used and proved).
- Any lower bound for `E_B(X)`, or sharpness of the exponent 3/4.
- Any comparison with the literature (the 4/5 comparison in the note is a literature statement, not checked by Lean).
- Any statement about Goldbach's problem.

## Replay

    lake exe cache get
    lake build
    lake env lean Audit.lean

`Audit.lean` prints the definitions, the six headline statements, the axioms of the five theorems (expected: `propext`, `Classical.choice`, `Quot.sound`), and a scan of every constant the five modules add.

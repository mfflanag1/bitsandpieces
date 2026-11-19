# Fermat pseudoprimes with two prime factors: an X^{3/4} bound uniform in the base

Let E_B(X) count the n ≤ X with n = pq (p, q prime, possibly equal) and B^{n−1} ≡ 1 (mod n). For X ≥ 4:

- **E_B(X) ≤ 10·X^{3/4}(1 + log²X)** uniformly for 2 ≤ B ≤ X;
- **E_B(X) ≤ X^{3/4}(3 + ⌈log₂B⌉² + 2 log X)** for every B ≥ 2, so E_B(X) ≪_B X^{3/4}(1 + log X).

At B = 2 this improves the exponent 4/5 of Luca–Ralaivaosaona–Jiménez Urroz (Thm 3.1, *On pseudoprime RSA moduli*, 2025). The proof is one page and elementary: pair the two prime factors separately at each value of gcd(p−1, q−1).

## Status

| Claim | Status |
|---|---|
| Theorem 1 (explicit bound for every B ≥ 2, X, G) | **Lean-certified**: `SemiprimeFermat.exceptional_card_le` |
| Corollary 2(1), fixed base | **Lean-certified**: `exceptional_card_fixed`, `exceptional_isBigO_fixed` |
| Corollary 2(2), uniform in 2 ≤ B ≤ X | **Lean-certified**: `exceptional_card_uniform`, `exceptional_isBigO_varying` |
| Comparison with the published 4/5 exponent | Literature statement, not machine-checked |
| Novelty or priority | **Not claimed.** Not found in the sources listed in §3 of the note; the common-gcd criterion is classical (Granville–Pomerance, §8) |

Every Lean declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide` occurs. `lean/STATEMENTS.md` maps each declaration to the note and lists its scope limits; for example, B ≥ 2 is required.

## Contents

- `paper/semiprime_fermat.pdf` (and `.tex`): a 3-page note.
- `lean/`: the Lake project (Lean 4.32.1, Mathlib v4.32.1), with `Audit.lean` and `STATEMENTS.md`.
- `checks/bruteforce.py`: an independent standard-library count of E_B(X) for X ≤ 10⁶ against all three bounds, with its output.
- `verification/`: the build and audit logs from the staging replay.
- `VERIFICATION.md`, `LICENSE`, `SHA256SUMS`.

## Verify

```sh
shasum -a 256 -c SHA256SUMS
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
cd ../checks && python3 bruteforce.py        # about 15 s; expects "violations: 0"
```

## Disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted the proof, the Lean code and the checker. All review to date is by AI systems; no human specialist has refereed this work. The Lean statements are kernel-checked.

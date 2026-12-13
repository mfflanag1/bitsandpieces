# Erdős #273: one-outer-prime fibres

**Partial result.** For distinct shifted-prime moduli p−1 (prime p≥5), two finite-cover scenarios are impossible: (A) each modulus has at most one distinct odd prime divisor; (B) each modulus is 2^a3^b or 2^a3^b q^e with q prime≥11. Exponents, the number of different primes across the family, and modulus sizes are unrestricted in both cases. These are infinite subclasses, not a full resolution.

Proof and source scope: `THEOREM.md`. Second review: `INDEPENDENT-REVIEW.md`. Reproduce with standard Node.js:
```sh
sha256sum -c SHA256SUMS   # macOS: shasum -a 256 -c SHA256SUMS
node verify.cjs
node independent.cjs
```
No priority claim.

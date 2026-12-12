# Erdős #25: bounded earlier compatible-gcd diversity

**Partial result.** This is not the unrestricted conjecture.

The excluded set has natural density, equal to its full periodic footprint, when each congruence class sees at most a fixed number of distinct nontrivial compatible gcds with earlier classes. No bound on the gcd values or prime rank is assumed. A self-contained proof and strict-separation examples are in THEOREM.md. The independent audit documents overlap with prior work and the exact limits of verification.

Run with Node.js (standard library only):
```sh
sha256sum -c SHA256SUMS                   # macOS: shasum -a 256 -c SHA256SUMS
node verify.cjs
node independent.cjs
```

Both scripts are finite regression checks; the proof, not the scripts, establishes the infinite-family theorem. The unrestricted logarithmic-density problem remains open. No priority claim or public posting is made.

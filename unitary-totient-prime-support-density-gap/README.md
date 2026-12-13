# A prime-support density gap for unitary-totient-multiperfect integers

If the unitary totient φ*(N) divides N and the largest prime factor X is sufficiently large, an absolute positive fraction of all primes through X must be missing from N. Prime exponents are unrestricted. This extends Yamada's consecutive-prime-support exclusion; it neither gives a classified list of all N nor resolves the distinct unitary Lehmer problem φ*(N)|N−1.

The main result is an analytic proof, relying on standard PNT, Mertens, Brun–Titchmarsh and Bombieri–Vinogradov, and Yamada's cited two-prime sieve bound. It does not claim explicit ε or numerical cutoff X₀.

```sh
sha256sum -c SHA256SUMS
node replay.cjs
```

The exact arithmetic replay verifies 12 known examples and eight small controls for prime-support incidence, prime-power logarithm correction, and moment identities. It does not establish the asymptotic analytic estimates or search for further examples.

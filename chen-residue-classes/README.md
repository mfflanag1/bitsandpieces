# Chen representations at a prescribed even centre in residue classes

Author: Maxwell Flanagan. Staging copy; not published.

Notation: `N` is a large even integer, `L = log N`, `I = [N/4, N/2)`, `S(n)` is the binary singular series (factor 2 included), and `H = S(N) N / L^2`. An integer `m` is a **Chen endpoint** if it is prime, or `m = uv` with primes `N^0.108 < u < v` and `v > N^0.51`.

## Statements

The paper is `paper/chen_residue_classes.tex` (PDF alongside).

**(A) Localized Chen bounds on progressions.**

- *Theorem 1.2 (localized Chen).* Fix `W` and `B`. For every admissible class `c mod W` (meaning `gcd(c(N-c), W) = 1`) and every interval `J` in `[N/5, 4N/5]` of length at least `N/L^B`, there are at least `0.03 S(NW)/phi(W) * |J|/L^2` primes `p` in `J` with `p = c mod W` and `N-p` a Chen endpoint.
- *Theorem 1.3 (almost all moduli and classes).* For `R <= N^(3/5)`, all but `O_A(R^2/L^A)` admissible pairs `(q, a)` with `R < q <= 2R` satisfy the same bound with constant `0.02` and modulus `q`. This holds on a fixed family of at most `L^4` windows of length about `N/L^3`.
- *Corollary 1.4 (source progressions).* Take representations `N = w + rm` with `w` in `I` and `r` a prime in `(N^0.108, sqrt N]`, and put `Q = 210(r-1)`. For all but `o(H)` of them, the progression `w + jQ` (with `j <= N/(L^3 Q)`) contains many indices with `w + jQ` prime and `N - w - jQ` a Chen endpoint. It also contains many indices with the roles swapped. The indices in the two orientations may differ.

**(B) Selecting common divisors.** Here `k` is a fixed even integer and `D_k = 2^(v_2(k)+2) * prod over odd primes l with (l-1) | k of l^(1+v_l(k))`. For example `D_2 = 24`.

- *Theorem 1.5.* There are `>>_k H` primes `p` in `I` with `q = N - p` a Chen endpoint such that, whenever `q = uv`, `gcd(u^k - 1, v^k - 1) = D_k`. This is the least possible value.
- *Proposition 1.6 (k = 2).* There are `>> H` such rows with `gcd(u^2-1, v^2-1) = 24` and both `gcd(p^2-1, u^2-1)` and `gcd(p^2-1, v^2-1)` dividing 240. All three gcds can be made equal to 24 when `N mod 8` is in `{0, 2, 6}` and `N mod 5` is in `{0, 1, 4}`.
- *Theorem 1.7 (forced blocks).* For fixed disjoint prime blocks `S_1, ..., S_m` with enough harmonic mass, the gcd can be required to equal `D_k * d`, where `d` is squarefree, supported on the union of the blocks, and has a prime factor in each block.
- *Theorem 1.8 (prescribed root class).* The minimum-gcd lower bound extends into a prescribed root class modulo a fixed set `R` of large primes, provided the sum of `gcd(k, l-1)/(l-1)` over `l` in `R` is small.

In (B) the counted rows may all be genuine Goldbach pairs (`q` prime). The gcd condition constrains only the semiprime rows. Nothing here proves a Goldbach representation of `N`.

## Status

| Category | Content |
|---|---|
| **Lean-certified** | Lemma 4.1 (arithmetic of `D_k`), in `lean/PrimitiveGcd/Basic.lean`. The theorems are `PrimitiveGcd.D_dvd_pow_sub_one_of_coprime`, `PrimitiveGcd.coprime_D_of_prime`, `PrimitiveGcd.D_dvd_pow_sub_one`, `PrimitiveGcd.D_dvd_gcd`, `PrimitiveGcd.padicValNat_D`, `PrimitiveGcd.mem_oddSupp`, `PrimitiveGcd.exists_unit_pow_ne_one`, `PrimitiveGcd.D_two`, `PrimitiveGcd.D_four` and `PrimitiveGcd.D_six`. Together they give: `D_k` divides `gcd(u^k-1, v^k-1)` for primes `u, v > k+1`; the exact `l`-adic valuations; local exactness; and `D_2 = 24`, `D_4 = 240`, `D_6 = 504`. Axioms used: `propext`, `Classical.choice`, `Quot.sound` only. |
| **Written proof only** | Theorems 1.2, 1.3, 1.5, 1.7, 1.8, Corollary 1.4 and Proposition 1.6. These rely on classical results that are cited and not reproved: Bombieri–Vinogradov, Bombieri–Vinogradov for convolutions, the Jurkat–Richert linear sieve, Chen switching, Selberg's upper sieve, Brun–Titchmarsh, the large sieve, and the prime number theorem in short intervals and progressions. The numerical constant (net coefficient `> 0.03717`) is an exact-rational certificate in `checks/`. |
| **Conditional / not proved** | Effective thresholds `N_0` (none are given). A common index carrying both orientations in Corollary 1.4. A lower bound bridging the two regimes of Theorem 1.8. Any Goldbach statement. |

Excluded from this folder:

- A "typical centre" asymptotic and replacement-set construction for clean semiprime rows (research note `RESERVOIR.md`). Its proof depends on a separate unpublished major/minor-arc calculation, so it is not self-contained.
- A stride-210 "offset" theorem and a conditional original-stride variant.
- Remarks on Fermat and Miller–Rabin tests.

Limitations recorded by the source verification notes:

- No complete audit was made of the external theorems.
- No specialist priority review was made.
- No numerical onset is claimed.

## How to verify

Lean (needs elan; downloads the Mathlib cache):

```
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

The audit must print `[propext, Classical.choice, Quot.sound]` for each of the ten theorems. It ends with an evaluation-only table for `k = 2, 4, 6`.

Checkers (Python 3 standard library only):

```
cd checks
for f in weighted_check check_transport check_projection check_offset check_primitive check_diagonal_test; do
  python3 -I -B $f.py
done
```

Compare the output with `checks/*.out.txt`.

Paper: `cd paper && latexmk -pdf chen_residue_classes.tex`.

Integrity: `shasum -a 256 -c SHA256SUMS`.

## Provenance

The proofs come from three AI-assisted research logs:

- a small-source campaign: the localized Chen estimate, the large-sieve projection, and the transport to source progressions;
- a paired-markers campaign: the minimum-gcd theorem, its `k = 2` refinement, and the block variants;
- a Lean certification pass: the `D_k` arithmetic.

The paper restates and completes these arguments. `VERIFICATION.md` lists the referee issues and the replay.

Prior art: Lu and Cai (Sci. China Ser. A 42 (1999)) prove a Chen theorem in prescribed residue classes for almost all moduli up to a small power of `N`.

Sources checked:

- the works cited in the paper;
- the references named in the research logs: Lu–Cai; Salmensuu, arXiv:2106.00778; Bach–Shallue, arXiv:1308.0880; Harper, arXiv:2412.19644.

The last three were not reread in this pass. The fixed-centre combinations above were not found in the sources checked. No exhaustive novelty search was made, and no priority is claimed.

## AI disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which drafted proofs, Lean code and checkers. All review to date is by AI systems; no human specialist has refereed this work. The Lean statements are kernel-checked; the written proofs are not.

## Licence

Code: MIT. Text and figures: CC BY 4.0. See `LICENSE`.

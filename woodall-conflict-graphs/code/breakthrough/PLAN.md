# Breakthrough effort: Woodall tau=3, rho>=4 == ACZ Question 8.1 at rho=4

## The prize
Unit Woodall at tau=3 is open exactly on rho(3,D)>=4. Its matroid form is ACZ
Question 8.1 at rho=4: for a sink-regular (3,4)-bipartite digraph D, are there
disjoint bases Q1,Q2,Q3 of M1(D,1) with M1|(Q1 u Q2) strongly base orderable (SBO)?
Affirmative for rho<=3 (ACZ Thm 6.8, via rank-3 Lemma 6.7). OPEN for rho=4.

## Main line of attack (the one that could be a breakthrough)
CHARACTERIZE the matroids M1(D,1) realizable by a sink-regular (3,4)-bipartite
digraph, then PROVE they all satisfy the dodge (some pair-union SBO).
- Pure-matroid route is DEAD (refuted: GF(2) rank-4-on-12 counterexamples).
- Decomposable M1 reduce to ACZ rank-3 (proven). Open case = CONNECTED M1.
- So: understand what M1 can be, and use that structure (not general matroid theory).

## Tracks
A. THEORY: exact ACZ M1 construction (crossing-submodular / count matroid /
   Dilworth truncation?); identify M1's matroid class; literature on SBO/dodge there.
B. CATALOG: correctly enumerate realizable M1 (CORRECT tau=3 filtering!), up to iso,
   with invariants (representability, minors, gammoid, SBO, dodge). Find structure.
C. SOUND DECIDER: sound (certifiable-UNSAT) decider for the odd-hole profile-
   relaxation, to actually execute per-length odd-hole exclusions (C5 @ N=11).

## GUARDRAILS (mandatory, learned from 4 rounds of walked-back overclaims)
1. Every claim tagged: PROVEN / COMPUTED / CONJECTURED. No blurring.
2. UNSAT from any solver is suspect until certified or cross-checked; state the
   soundness argument explicitly or label the result unsound.
3. tau (min dicut) must be computed CORRECTLY (a bipartite down-set is fixed by its
   source-subset AND may exclude covered sinks; every (3,4)-instance has tau<=3 via
   V minus an in-degree-3 sink). The prior audit had a bug here.
4. Before claiming novelty, check GHS 2022 / ACZ 2023 / sequels don't already have it.
5. Report negative results and dead ends plainly. A found counterexample is as
   valuable as a proof.

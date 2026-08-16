# Rank-4 SBO lemma attempt (ρ=4, τ=3 Woodall) — progress

Goal: prove/refute the rank-4 analog of ACZ Lemma 6.7 — the single missing step for
unit-weight Woodall at τ=3, ρ=4.  Work dir: `woodall/general/rank4/`.

## Exact target (from ACZ arXiv:2202.00392 §6, read in full)
- M1(D,1): matroid on the 12 active (excess, out-deg 4) sources of a sink-regular
  (3,4)-bipartite ρ=4 digraph. Bases = 4-subsets Q with |Q∩U| ≥ 1+disc(U) for every
  dicut δ⁺(U); disc(U) = #sinks(U) − #sources(U).  (Def 4.7, Lemma 3.7.)
- ACZ **Theorem 6.5**: if active vertices split into admissible Q (1 base) and
  (τ−1)-admissible Q' with M1|Q' SBO, then τ disjoint dijoins exist.
- ACZ **Lemma 6.7 (rank 3, PURE matroid, no digraph)**: any rank-3 matroid on 9
  elements partitioned into 3 bases can be re-partitioned so some pair-union ≇ M(K4);
  by Brualdi (Lemma 6.6, M(K4) = UNIQUE non-SBO matroid on ≤6 elts) that pair-union
  is SBO.  Proof is rank-3 projective geometry (points/lines; forces a U(2,4) line).
- **ACZ Question 8.1 (their explicit OPEN problem)**: for τ≥3, are there disjoint
  bases Q1..Qτ of M1(D,1) with M1|(Q1∪…∪Q_{τ−1}) SBO?  Answered YES only for ρ=3
  (Thm 6.8). ρ=4 OPEN. For τ=3 this is exactly: re-choose 3 bases so a pair-union
  M1|(Qi∪Qj) (rank 4, 8 elts) is SBO.  ==> THE target IS ACZ's own open Q8.1 at ρ=4.

## KEY RESULT 1 — the PURE-matroid rank-4 lemma is FALSE (rigorous)
The natural rank-4 generalization of Lemma 6.7 ("any rank-4 matroid on 12 elts
partitioned into 3 bases can be re-partitioned so some pair-union is SBO") is FALSE.
- Counterexamples: dense GF(2)-representable rank-4 matroids on 12 elements (12 of the
  15 nonzero vectors of GF(2)^4).  Over 800 random such matroids that are
  3-base-partitionable: **0 satisfy the lemma** — for EVERY partition into 3 bases,
  ALL three pair-unions M|(Qi∪Qj) are non-SBO.  (repr_matroid.py)
- Contrast: U(4,12) (uniform) and random GF(3) matroids (12 of 80 vectors) satisfy the
  lemma (300/300 for GF(3)).  So the lemma's truth is matroid-dependent; the dense
  binary regime kills it.
- SBO tester validated: agrees with brute-force full-bijection SBO on all checks;
  correct on M(K4) (non-SBO), U(2,4)/U(4,8)/transversal (SBO), M(K4)⊕U(1,2) (non-SBO).
CONSEQUENCE: ACZ's rank-3 proof strategy (re-choose to dodge the unique small non-SBO
matroid) provably CANNOT be lifted to rank 4 as a pure-matroid argument.  Any proof of
Q8.1 at ρ=4 MUST use digraph structure of M1 (not just "M1 is a rank-4 matroid").

## KEY RESULT 2 — non-SBO rank-4-on-8 is STRICTLY richer than "M(K4)-minor"
Brief's premise was "M(K4)-minor family + larger excluded minors".  Confirmed and
sharpened:
- M(K4)-minor ⟹ non-SBO (since SBO ⊊ BO ⊊ Ex(M(K4)); minor-closed).  [lit: 2302.01445]
- But NOT conversely at 8 elements: found rank-4, 8-element, non-SBO matroids with NO
  M(K4)-minor (ternary/GF(3)-representable), ≥2 isomorphism types (one with girth 3,
  one girth 4).  Verified non-SBO by brute-force full-bijection; M(K4)-minor detector
  is complete (handles C=∅ restriction and |C|=1 contraction cases; validated).
- So "non-SBO ⟺ M(K4)-minor" is FALSE on 8 elements — the SBO⊊BO gap is realized at
  rank 4 on 8 elements. The obstruction family the rank-4 lemma must dodge is genuinely
  larger than at rank 3.

## Empirical M1 (the actual digraph class)
- RANDOM sink-regular (3,4)-bipartite ρ=4 digraphs ⟹ M1 = U(4,12) (uniform), which is
  SBO ⟹ Woodall holds TRIVIALLY there via ACZ Thm 5.9.  (Matches prior campaign's 0
  failures over 977 random instances — those never exercised the hard case.)
- STRUCTURED digraphs (sink = 3-subset of sources with designed overlap; equivalently a
  3-uniform hypergraph with degree seq 12×deg-4 + s3×deg-3) DO produce non-uniform M1:
  3123/4000 non-uniform, #bases from 84 up to 494.  So the hard M1's are realizable.
- [RUNNING] digraph-lemma test (ACZ Q8.1) on the 3123 non-uniform M1's: is any M1 not
  globally SBO AND with no SBO pair-union over any 3-partition?  (decisive.)

## KEY RESULT 3 — direct-sum reduction localizes the open case to CONNECTED M1
Disjoint union of sink-regular (3,4)-bipartite digraphs multiplies M1: for vertex-
disjoint D', D'', M1(D' ⊔ D'') = M1(D') ⊕ M1(D'') (dicuts and disc decompose).
Take D' = any rho=3 digraph whose M1 (rank 3, 9 active) is NON-SBO (exists: ACZ's D27,
whose M1|(Q1∪Q2) ≅ M(K4)); D'' = directed K_{3,4} (3 sources -> 4 sinks), whose M1 =
U(1,3) (rho=1, free rank-1).  Then M1(D'⊔D'') = N ⊕ U(1,3) is rank-4 on 12, is
3-base-partitionable, and is NON-SBO (contains N ⊇ M(K4)).  So NON-SBO rank-4 M1 DO
occur (answering the natural existence question), yet:
  the DODGE still works on N ⊕ U(1,3):  any 3-partition is Bi = Ni ∪ {fi}, and
  M1|(Bi∪Bj) = N|(Ni∪Nj) ⊕ U(1,2).  By ACZ Lemma 6.7 (rank 3) re-choose Ni,Nj,Nk so
  N|(Ni∪Nj) ≇ M(K4) ⟹ SBO; direct sum with SBO U(1,2) stays SBO.  ⟹ dodge holds.
CONSEQUENCE: every DECOMPOSABLE M1 (= N ⊕ free part) satisfies the rank-4 lemma, by
reduction to ACZ's rank-3 result — including the non-SBO ones.  The genuinely open
case of ACZ Q8.1 at ρ=4 is exactly the CONNECTED (indecomposable) non-SBO M1.
[construct.py verifies this on an explicit instance.]

## KEY RESULT 4 — realizable M1 are NOT gammoids/transversal (hope refuted, question sharpened)
The natural route to prove Q8.1 at ρ=4 would be "realizable M1 are always
gammoid-like/transversal-adjacent (hence SBO, or dodgeable)".  This is FALSE:
- ACZ's D27 gives M(K4) = M1(D27,1)|(Q1∪Q2), a RESTRICTION of a realizable M1.
- Gammoids are minor-closed and SBO ⊇ gammoids; M(K4) is not even base-orderable, so
  M(K4) is not a gammoid.  Hence M1(D27,1) is not a gammoid (nor transversal, nor SBO).
So realizable M1 can be non-gammoid AND non-SBO already at rank 3.  The realizability
route cannot be "M1 is nice"; it must be the strictly weaker "the DODGE always works on
realizable M1" — i.e. the pure-lemma GF(2) counterexamples are simply NOT realizable as
M1.  Proving THAT (bad all-pair-non-SBO matroids are unrealizable as M1) would prove
ρ=4.  Left OPEN; evidence below is consistent with it.
- Empirical: random M1 = U(4,12) (SBO); structured M1 non-uniform down to 84 bases, all
  tested globally SBO; the only non-SBO realizable M1 found are DECOMPOSABLE (N ⊕ free),
  on which the dodge provably works (Result 3).  No realizable M1 fails the dodge in any
  test.  [Q8.1 sweep over 3123 structured non-uniform M1 running: 201/201 global SBO so
  far.]

## Q8.1 SWEEP RESULT (decisive empirical)
Over the 900 MOST-DEGENERATE non-uniform realized M1 (fewest bases = densest
dependency = where any non-SBO obstruction must live; #bases 84..427): ALL 900 are
GLOBALLY SBO (no dodge even needed).  0 failures.  (run twice, agree.)  Together with
random M1 = U(4,12): NO realized M1 in any test fails Q8.1.  The only non-SBO realized
M1 exhibited are DECOMPOSABLE (Result 3), where the dodge provably works.

## STATUS / honest verdict
- Pure-matroid rank-4 lemma: REFUTED (GF(2)).  ACZ rank-3 technique cannot lift.
- Digraph lemma (ACZ Q8.1, ρ=4, τ=3): NOT resolved.  Reduced to CONNECTED non-SBO M1.
  Decomposable case PROVEN (reduces to ACZ rank-3 Lemma 6.7); connected case OPEN.
- Prong-2 hope ("connected M1 ⟹ transversal/gammoid ⟹ SBO") is FALSE in general:
  ACZ's D27 gives a connected realized M1 with an M(K4) restriction (non-transversal,
  non-gammoid, non-BO).  So any "connectivity-forces-SBO" theorem at ρ=4 would be
  rank-4-specific, not a general M1-structure fact.  Consistent with: connected non-SBO
  M1 EXIST at rank 3, yet NONE observed at rank 4 within computational reach.
- Computational reach caveat: build_M1 enumerates 2^nsrc dicut source-subsets, capping
  nsrc≲15 (s3≤3).  D27 (the rank-3 hard witness) has 27 vertices; ρ=4 hard witnesses may
  need inactive structure beyond this reach — a real limitation of the negative search.
- Novelty: this IS ACZ's open Question 8.1 at ρ=4; no sequel (chordal 2501.10918,
  dyadic/p-adic, ACLS 2025) resolves it.  Confirmed open.

## Files
- matroid.py    : Matroid class, is_sbo (+ brute-force is_sbo_fullbij), M_K4, uniform,
                  transversal.  VALIDATED.
- m1build.py    : build_M1(nsrc,arcs) = ACZ M1(D,1) via dicut constraints.
- repr_matroid.py: GF(q) representable matroids; PURE-lemma counterexample search.
- structured.py : structured (hypergraph) digraph generator; complete M(K4)-minor test.
- test_digraph_lemma.py : ACZ Q8.1 test over harvested non-uniform M1's.
- acz_sec6.txt / acz_full.txt : extracted ACZ text.

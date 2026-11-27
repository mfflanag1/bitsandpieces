# Model review of the Lean statements (Theorems B, C, C*), 27 Nov 2026

*This is a model review: it was written by an AI model (Claude), not by a referee. It is copied
from the working project with module paths renamed to this project's layout and local paths
removed. The stale text listed in §5 has since been fixed.*

Reviewer: Claude (AI model), doing a hostile statement review per a written brief (not included). Everything was read-only except this file.
Paper: `monotone-selector-five-players/note/main.tex`. Lean: `MonotoneSelector/Selector/{Defs,Main,Check,Vertices,Classes,Sanity}.lean`,
`Data/VertexFacts.lean`, one data file header, the statements of L25–L41, and the reused `PaddingHC.lean`.
That file is byte-identical to the folder's `lean/PaddingHC.lean`.
**No Lean builds were run.** One Python script was run, from a scratch directory, read-only (not included).
Proofs and axioms are out of scope here; the caller reports that they are kernel-checked and audited.

**Verdict: YES-WITH-STATED-GAPS.** No definition and no main statement mismatches the paper. The gaps:
- the full Theorem B is conditional on two cited facts, which are taken as hypotheses;
- it covers the representatives only;
- the duality clause, the orbit transfer and the sharp classification are not formalized.

## 1. Definitions

| Lean | Paper | Assessment |
|---|---|---|
| `PaddingHC.Core` (`x(N)=w(N)`, `w T ≤ x(T)` for all `T` incl. `∅`) | l. 55–56 | Faithful. `w ∅ < 0` is allowed (paper: `v(∅)=0`), so "balanced" is slightly more general (harmless). |
| `PaddingHC.Exact` (every `T`, incl. `∅`) | l. 57–59 | Faithful; it forces `v(∅)=0`. |
| `Balanced` = nonempty core | l. 57 | Faithful. |
| `BlockFamily`, `P1`, `P2`, `Safe` | Def. `def:family` l. 232–241 | Faithful. Balancedness and nonempty blocks are not in the structure. `theoremC`/`theoremCstar` take balancedness as `hbal`. In Theorem B, exact ⇒ balanced, and `Sanity.orbit_masks_shape` proves the blocks nonempty and proper. `P1` includes `U = N`, as the cone of l. 466 does. |
| `gmin`, `envW`, `envStar` | l. 347–348, 368–369 | Faithful; `W(∅)=0` is the TU convention. The `S = univ` branch is tested first, which only matters at `n = 0` (see `theoremC`). |
| `ofMask`, `r`, `q`, `k23`, `topoOf`/`blk` | l. 427–429, 459 | Faithful. Bit `p` is player `p` (no shift); games `0..4` = `r0,r1,q0,q1,q2`; `blk B s k = B[3s+k]` = `B_sk`. |
| `orbitMasks`, `certifiedIstar` | Table `tab:orbits` | **Script-checked:** all 20 rows equal the mask column, the block-string columns and the certified-`i*` column (certified ∪ fails = {0..4}). They equal the classification JSON representatives. The 44 cert-file names equal `certifiedIstar`. |
| `InLambda` | `Λ`, l. 145 | Faithful (`λ ≥ 0`, `λ_∅ = λ_N = 0`, column sums 1). |
| `BSIneq` | l. 146–147 | Faithful (`≤`; the sum over all `S` is harmless because `λ_∅ = λ_N = 0`). |
| `lamOf`, `vtx`, `vertexData` | the 1,291 vertices, l. 149–151 | **Script-checked:** the 1,291 Lean vertices are pairwise distinct. They equal my own exact enumeration (all supports of size ≤ 5 among the 30 proper coalitions with independent columns and a positive solution) and equal `inputs/n5_balanced_vertices_exact.json`. `InLambda (vtx t)` is proved in Lean (`vertexData_ok` + L29). |
| `CStarVertices` | (c*) in vertex form | Faithful: all exact `v` with P1 and P2, arbitrary grand worths, every listed vertex. |
| `BondarevaShapley5`, `VertexReduction` | l. 146–151 | See §3(b). |

## 2. Main theorems

| Paper | Lean | Verdict |
|---|---|---|
| `thm:C` (l. 346–355) | `theoremC`: balanced games, (P1), `Balanced envW` ⇒ `Safe`; adds `0 < n` | FAITHFUL. It is slightly stronger in setting: the arc type is arbitrary, and P2 and nonempty blocks are not needed. `0 < n` is harmless, see (c). |
| `thm:Cstar` (l. 367–377) | `theoremCstar`: same, with `istar : Fin n` and `Balanced (envStar istar)` | FAITHFUL (same generality). |
| `thm:B`, computer part | `theoremB_vertices t istar (h : istar ∈ certifiedIstar[t])`: `CStarVertices (topo t) istar` | FAITHFUL to the certified claim (BS inequality at all 1,291 vertices). It is WEAKER than `thm:B` as printed. |
| `thm:B` at `i* = 0` | `theoremB_istar0` | FAITHFUL (same part). |
| `thm:B` | `theoremB hBS hVR …`: `Balanced (envStar istar) ∧ Safe` | WEAKER: conditional on `BondarevaShapley5` and `VertexReduction`; 20 representatives only; no duality clause; no orbit clause. |

## 3. The specific checks

**(a) `theoremB_vertices` is unconditional and encodes the paper's claim.** The statement depends only on `Defs.lean` semantics and on `vertexData` (through `vtx`). `Check.lean` is not part of the statement, so a wrong checker cannot weaken it; it could only make a data file fail to build.

The chain from a passing check to the game statement is:
1. Each data file proves `checkRange vertexData <orbit masks> i* j lo hi certs = true`. The script checked that the masks equal `orbitMasks[o]`, and that the 100 files cover `[0,1291)` for all 88 `(orbit, i*, j)` triples, with no extra triple.
2. L37 `checkRange_sound` turns this into the semantic `CaseOK` for every `t ∈ [lo,hi)`.
3. L41 `cstar_of_cases` turns `CaseOK` for both `j` into `CStarVertices (topoOf Bm) istar`.
4. `Classes.orbit_XX` takes `istar` from a literal list. `Main` feeds it `h : istar ∈ certifiedIstar.getD t []`, so the two lists must agree for the proof to typecheck.

`CaseOK` quantifies over every exact family with P1, P2 and `G_{r_j} ≤ G_{r_{1-j}}`, and over every choice function `ch` (a superset of the paper's undominated multi-game choices). It is therefore exactly the paper's `ε_{λ,a} ≤ 0`.

The hypotheses are non-vacuous: `Sanity.theoremB_hyps_satisfiable` gives sources `1_N` and sinks `2·1_N` on all 20 topologies, with unequal grand worths.

The vertex list is complete (§1). Without that, `theoremB_vertices` would still be true but weaker; completeness matters only for `hVR`.

**(b) The two hypotheses of `theoremB`.**
- `BondarevaShapley5`: ∀ W, `W ∅ = 0` → BS inequality at every `λ ∈ Λ` → `Balanced W`. This is the hard direction, as the paper cites it (l. 146–148), restricted to proper coalitions. That restriction is equivalent to the version that includes `N`. `W ∅ = 0` is necessary, because Lean's `Core` contains the row `W ∅ ≤ 0`. In `theoremB` it is discharged for `envStar`. The statement is correct and true.
- `VertexReduction`: ∀ W, BS at the 1,291 `vtx` → BS at every `λ ∈ Λ`. This is correct and true. `Λ` is a bounded polytope, every vertex is a basic solution with support ≤ 5, the list equals the complete enumeration, and BS is affine in `λ` with weights summing to 1.

Both are clearly labelled: in the docstrings ("cited in the paper, NOT formalized here"), in the `hBS`/`hVR` names, in the `theoremB` docstring and in STATEMENTS note 1. Both are true theorems, so `theoremB` is not vacuous.

One nit: STATEMENTS says "no finite-dimensional Farkas/LP duality is available" in Mathlib. That is overstated. Mathlib has `ProperCone.hyperplane_separation*` (Farkas for closed cones) and Krein–Milman. What is missing is the closedness of finitely generated cones and the basic-solution plumbing. Both facts are formalizable, though not done.

**(c) `0 < n` in `theoremC`.** This matches the paper: the proof takes "any player `i*`" (l. 352), and `N` is implicitly nonempty. At `n = 0` the Lean conclusion is trivially true anyway: pick core points from `hbal`, and the arc condition ranges over `Fin 0`. So nothing is lost.

**(d) Not formalized: confirmed.** There is no permutation or relabelling (no `Equiv.Perm`), so the orbit clause (l. 449, 451–454) is missing. There is no minimax or `lem:duality`, so the "no per-player weights give `Σ E_k(d_k) > 0`" clause is missing. The sharp classification (4,440 configurations to 20 orbits) is taken as given: the table is hard-coded, and only union `N`, empty intersection and nonempty blocks are checked. Also absent: `lem:obstruction`, `rem:cstar`, `prop:cover` and its corollaries, and Example `ex:notabc`.

## 4. Traps

- **ℝ vs ℚ:** games are real-valued (as in the paper); the checker is over `ℕ`/`ℤ` with rational semantics through `lamOf`.
- **Fin indexing:** players `0..4` match the paper (Theorem A's `p hn k` shift is separate); `r j = j`, `q k = 2+k`.
- **≤ vs <:** all match.
- **Missing constraints:** P2 covers every `U ⊉ B`, including `∅`. The paper's choices "on the support" are covered by `∀ ch`.

## 5. Stale text (I did not edit it; fixed since)

- The `Main.lean` module docstring says the lemma files "may still contain `sorry`".
- STATEMENTS note 7 says "none except L01 is machine-proved yet", and the layout table says "proof `sorry`".
- A grep finds no `sorry`/`admit`/`native_decide`/`axiom` token outside comments.

Update this text if the lemmas are confirmed complete.

## 6. Old `lean/` vs the new development

The old `lean/` holds `PaddingHC.lean` (Theorem A, every `n ≥ 4`). Its STATEMENTS ends "Theorems B, C, C* are not formalized".

The new development reuses that file unchanged and adds:
- Theorems C and C*, proved for any `n`, any finite node set and any arcs;
- the certificate part of Theorem B, unconditional, for all 20 representatives and all 44 certified `(orbit, i*)` pairs. All 146,894 certificates are kernel-checked by `decide +kernel` through an independently written checker with proved soundness. Theorem B's statement depends only on the definitions and the vertex list;
- the full balanced-and-safe form of Theorem B, conditional on BS and the vertex reduction;
- the sanity checks.

## 7. README gap wording

> **Lean.** Theorem A: `lean/PaddingHC.lean`, unconditional, every n ≥ 4. Theorems C and C\*: proved in Lean for any number of players and any finite family graph (`Selector.Main.theoremC`, `theoremCstar`; `theoremC` assumes n ≥ 1, which is trivial). Theorem B: Lean checks all 146,894 certificates in the kernel and proves, with no assumptions, that for each of the 20 representative topologies and each certified i\*, the shifted envelope W_{i\*} satisfies the balancedness inequality at all 1,291 listed vertices of Λ (`theoremB_vertices`). The conclusion "W_{i\*} is balanced, so every family is safe" (`theoremB`) assumes two cited facts as hypotheses: the Bondareva–Shapley theorem, and that these 1,291 points are all the vertices of Λ. The list was checked against an independent exact enumeration, not in Lean. Not formalized: the transfer from each representative to its whole orbit; the duality consequence (no per-player weights give Σ_k E_k(d_k) > 0, which needs Lemma `lem:duality`, via minimax); the sharp classification (4,440 configurations, 20 orbits), which is taken as given, as in the note; Lemma `lem:obstruction`, Proposition `prop:cover` and its corollaries.

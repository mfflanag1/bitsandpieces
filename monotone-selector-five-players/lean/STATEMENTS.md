# Lean statements: Theorems A, B, C and C* of the note

This directory is a self-contained Lake project (Lean 4.32.1, Mathlib v4.32.1), library
`MonotoneSelector` with roots `PaddingHC` (Theorem A) and `MonotoneSelector` (Theorems B, C,
C*). Build with `lake exe cache get && lake build`; see the README for the memory note.
`lake env lean Audit.lean` prints the axioms of every main theorem (results in
`BUILD_AND_AXIOMS.txt`). No `sorry`, `admit`, `native_decide` or axiom declarations.

* Part 1: Theorem A, `PaddingHC.lean`.
* Part 2: Theorems B, C and C*, `MonotoneSelector/Selector/`.
* `STATEMENT_REVIEW.md`: a model review (by an AI model, not a referee) of the Part 2
  definitions and statements against the note.

## Part 1 (`PaddingHC.lean`): Theorem A of the note, for every n ≥ 4

The file needs only `import Mathlib`. No `sorry`, `admit`, `native_decide` or new axioms.
`#print axioms theoremA`: `[propext, Classical.choice, Quot.sound]`.

Players are `Fin n` with `hn : 4 ≤ n`; `p hn k _` is Lean index `k` = paper player `k+1`.
The paper's raises `w_2`, `w_4` are `w hn 1 _` and `w hn 3 _`.

| Lean name | Mathematics |
|---|---|
| `Core`, `Exact`, `TotallyBalanced` | core; exactness; every subgame `w|_U`, `U ≠ ∅`, has a core point |
| `h` | Housman–Clark game: `h(i)=0`, `h(12)=h(34)=0`, cross pairs 1, triples 1, `h(1234)=2` |
| `v hn` | `v(S) = h(S ∩ {1,2,3,4})`, other players null |
| `R hn l _`, `w hn l _` | `R_l = N ∖ {l}`; `w_l = v + 1_{R_l}` |
| `seg hn a` | `x_a = (a, a, 1−a, 1−a, 0, …, 0)`; `seg_mem_core`: `x_a ∈ C(v)` for `a ∈ [0,1]` |
| `v_exact` | `v` is exact (Theorem A(1), exactness part) |
| `w2_tb`, `w4_tb` | `w_2`, `w_4` are totally balanced (Theorem A(3)) |
| `w2_not_exact`, `w4_not_exact` | `w_2`, `w_4` are not exact (Theorem A(3)) |
| `raises_are_single` | `w_2`, `w_4` differ from `v` only at `R_2`, `R_4`, by `+1`; player 1 ∈ `R_2`, player 3 ∈ `R_4` |
| `no_monotone_points` | no `x ∈ C(v)`, `y ∈ C(w_2)`, `z ∈ C(w_4)` with `x_1 ≤ y_1` and `x_3 ≤ z_3` |
| `no_monotone_selection` | for any class `D ∋ v, w_2, w_4` and any core selection `σ` on `D`, `σ` violates one-coalition monotonicity on one of the two raises (Theorem A(4)) |
| `theoremA` | the conjunction of the above |

Not formalized: the explicit description `C(v) = {x_a : a ∈ [0,1]}` and `C(w_l) = {p_l}` (only the
inequalities needed for (3) and (4) are proved), and the raises `w_1`, `w_3` (symmetric; not used).
Theorems B, C, C* are in Part 2.

## Part 2 (`MonotoneSelector/Selector/`): Theorems B, C and C* of the five-player note

Paper: `note/main.tex` of this folder (line numbers below refer to that file).
Directory `MonotoneSelector/Selector/`, namespace `Selector` (main theorems in
`Selector.Main`). Theorem A is `PaddingHC.lean` (Part 1); its `Core` and `Exact` are reused
unchanged.

### Layout

| File | Role |
|---|---|
| `Check.lean` | the certificate checker: plain `Nat`/`Int`/`List`/`Bool` code, kernel-reducible |
| `Vertices.lean` | the 1,291 vertices of `Λ` (generated) |
| `Defs.lean` | the mathematical definitions (games, block families, envelopes, `K_{2,3}`, `Λ`) and the semantics of the checker |
| `Data/O<orbit>_i<i*>_j<j>_p<part>.lean` (100 files) | the shipped certificates, re-encoded, each file one theorem `checkRange … = true := by decide +kernel` |
| `Data/VertexFacts.lean` | `vertexData.length = 1291`, every listed vertex lies in `Λ` (`decide +kernel`) |
| `Data/All.lean` | imports all data files |
| `gen/gen_data.py`, `gen/gen_classes.py`, `gen/index.json` | generators of the data files and of `Classes.lean` |
| `L01_…` – `L49_…` | one lemma per file, all proved |
| `Classes.lean` | generated assembly: the 44 certified pairs `(orbit, i*)` |
| `Main.lean` | Theorems C, C*, B, assembled |
| `Sanity.lean` | sanity checks (see below) |

* `lake build MonotoneSelector.Selector.Main` builds the main theorems and everything they
  need (this is all of Part 2).
* The data files and `Classes.lean` are generated, never edited by hand: rerun
  `gen/gen_data.py` then `gen/gen_classes.py` (both read the certificates in `../theorem_B/`
  read-only).

### Main theorems (`Main.lean`)

| Lean | Paper | Lines |
|---|---|---|
| `theoremC` | Theorem `thm:C` | 346–355 |
| `theoremCstar` | Theorem `thm:Cstar` | 367–377 |
| `theoremB_vertices` | Theorem `thm:B`, the computer-assisted part: `(c*_{i*})` at the 1,291 vertices, for all 20 classes and every certified `i*` (44 pairs) | 441–449, 456–520 |
| `theoremB_istar0` | the same at `i* = 0` | 441–445 |
| `theoremB` | Theorem `thm:B`: `W_{i*}` balanced and every family safe, **given** `BondarevaShapley5` and `VertexReduction` | 441–448 |

### Definitions (`Defs.lean`)

| Lean | Paper |
|---|---|
| `PaddingHC.Core`, `PaddingHC.Exact`, `Balanced` | core, exactness (l. 54–59); balanced = nonempty core |
| `BlockFamily`, `.P1`, `.P2`, `.Safe`, `.G` | Definition `def:family` (l. 232–241) |
| `.gmin`, `.envW`, `.envStar` | `g`, `W` (l. 347–348), `W_{i*}` (l. 368–369); value `0` at `∅` (TU game) |
| `ofMask`, `r`, `q`, `k23`, `topoOf` | masks and the `K_{2,3}` pattern (l. 314–315, 427–429); games `0..4` = `r_0, r_1, q_0, q_1, q_2` (l. 459) |
| `orbitMasks`, `topo`, `certifiedIstar` | Table `tab:orbits` (l. 528–561), checked against the source JSON and the table |
| `InLambda`, `BSIneq`, `lamOf`, `vtx` | `Λ` and the Bondareva–Shapley inequalities (l. 145–151) |
| `BondarevaShapley5`, `VertexReduction` | the two cited facts of l. 146–151 (see note 1) |
| `CStarVertices` | `(c*_{i*})` in vertex form for all exact families on a topology |
| `tau`, `famVal`, `ConePoint`, `CaseOK`, `evalF`, `fin5` | the reduction of §4.1 (l. 456–495): `τ_a`, a point of the cone `K_j`, one case `(j, λ)` |
| `Check.lean` | the strict verifier's steps (2)–(4) (l. 507–516), re-implemented |

### Lemmas

| File | Lemma | Paper step |
|---|---|---|
| L01 | `evalF_addTerm` | identity check, sparse forms |
| L02–L04 | `evalF_addForm`, `rowsAcc_le`, `certOK_sound` | "Certificates" (l. 490–495): `Σ y_r row_r = ε` with `y ≥ 0` on inequality rows gives `ε ≤ 0` |
| L05–L13 | `bit_iff_mem`, `supMask_iff`, `ofMask_31`, `ofMask_ne`, `blk_lt`, `fin5_facts`, `evalF_xsum`, `famVal_xkey`, `famVal_vkey` | masks and variable keys |
| L14–L17 | `wit_rows`, `p_rows`, `g_row`, `rowOf_sound` | "The cone" (l. 462–470): every valid row is `≤ 0` / `= 0` at a point of `K_j` |
| L18 | `evalF_epsForm` | the excess `ε_{λ,a}` (l. 472–478) |
| L19–L23 | `base_sound`, `reach_sound`, `dom_sound`, `top_sound`, `undomTable_lt` | (i) Domination (l. 480–485) |
| L24–L26 | `mem_prodLists`, `checkCases_sound`, `checkVerts_sound` | verifier step (3): no missing case |
| L27–L29 | `fracSum_spec`, `sum_lamOf`, `vertexOK_inLambda` | the listed vertices lie in `Λ` |
| L30–L32 | `exact_witness`, `exact_bs`, `single_game` | the witnesses `x^{a,S}` (l. 468–470); (ii) single-game cases (l. 486–488) |
| L33–L37 | `case_of_cert`, `sum_le_top`, `const_case`, `caseOK_of_req`, `checkRange_sound` | **the generic soundness lemma**: a data file that passes `checkRange` gives every case `(j, λ)` of its vertex range |
| L38–L41 | `gmin_k23`, `envStar_eq_tau`, `bsIneq_of_case`, `cstar_of_cases` | expanding the max in `W_{i*}`; both `j` (l. 458–460, 472–478) |
| L42–L49 | `gmin_le`, `balanced_empty`, `exact_balanced`, `P1_grand`, `shift_mem_core`, `envStar_ge`, `envW_ge`, `shift_arcs` | proofs of Theorems C and C* (l. 351–355, 373–377) |

### Theorem B certificates

* All **146,894** shipped certificates (44 files, all 20 classes, every certified `i*`, both `j`)
  are re-encoded into 100 Lean data files of at most 2,500 certificates each and checked by
  `decide +kernel`. The Lean checker re-derives the required case set itself (domination by
  reachability over the (P1)/(P2) facts, ties broken by index, `itertools.product` order) and
  walks the certificates in lockstep, so a missing, extra, reordered or wrong certificate makes a
  data file fail to build; it can never make a wrong theorem build.
* Encoding: certificate `[D, e_1, …, e_m]`, `D` the common denominator of `y` and `λ` (`D ≤ 40`),
  `e = code + 65536 · zigzag(D y_r)`; rows are rebuilt from the label code with range checks; the
  identity `Σ_r (D y_r) row_r − D ε = 0` is checked by exact sorted-sparse-form arithmetic.
* **Timing (first build, measured 26 Nov 2026 in the working project, Apple machine with 14 cores shared with other agents, load
  average 15-140 during the run).** All 100 data files pass. With 3 files in parallel, the
  wall time was 1,747 s (29 min). The per-file wall times sum to 5,233 s (about 87 min).
  Median 35 s. The 2,500-certificate files took 40-140 s; three took about 468 s during a load
  spike. Peak memory is about 10 GB per file, so run at most 3-4 in parallel: 14 at once filled
  swap and the disk. In a quieter measurement the kernel needed about 24 ms per certificate
  (45 s for 1,864). Expect about 60-90 CPU-minutes for the full set. Per-file log:
  `gen/build_times.log`. Once the data oleans exist, `lake build MonotoneSelector.Selector.Main`
  replays in about 10 s.

### Sanity (`Sanity.lean`, fully proved)

1. The hypotheses of Theorem B are satisfiable on all 20 topologies with unequal grand worths
   (sources `1_N`, sinks `2 · 1_N`; each `c · 1_N`, `c ≥ 0`, proved exact).
2. The checker accepts a genuine certificate (orbit 0, `i* = 0`, `j = 0`, vertex 3) and rejects a
   changed multiplier, an out-of-range label, a missing and an extra certificate.
3. Table data: 20 topologies of six nonempty proper blocks with union `N` and empty intersection;
   `i* = 0` certified in every orbit; the Lean undominated table of orbit 0 equals the generator's.

### Faithfulness notes (read these)

1. **Theorem B is split, and its full form is conditional.** `theoremB_vertices` is unconditional
   and is exactly what the certificates prove: for every exact family satisfying (P1), (P2) on
   the topology, `Σ_S λ_S W_{i*}(S) ≤ W_{i*}(N)` at each of the 1,291 listed vertices `λ` (each
   proved in Lean to lie in `Λ`). The paper's conclusion "`W_{i*}` is balanced" needs two facts the
   paper cites and does not prove: the Bondareva–Shapley theorem (hard direction) and "it suffices
   to check the vertices of `Λ`, and there are exactly 1,291" (an LP vertex argument plus the
   completeness of the enumeration, which the Python verifier re-derives but Lean does not).
   `theoremB` takes them as the hypotheses `BondarevaShapley5` and `VertexReduction`. Both are
   true. Neither is packaged in Mathlib: Mathlib has `ProperCone.hyperplane_separation*`
   (Farkas-type separation for closed cones) and Krein–Milman, but no packaged finite LP duality
   and no Bondareva–Shapley theorem. Both are formalizable but are out of scope here. **This is a weakening of the paper's Theorem B.**
2. **Representatives only.** Theorem B is stated for the 20 representative topologies. The
   transfer to every topology in an orbit (l. 451–454: relabelling, source and sink symmetry) is
   not formalized. The sharp classification (4,440 configurations, 20 orbits) is taken as given,
   as in the paper (l. 436–437).
3. **Not formalized:** Lemma `lem:duality` and the "Consequently … no choice of per-player
   weights gives `Σ_k E_k(d_k) > 0`" clause of Theorem B (needs a minimax theorem);
   Remark `rem:cstar`; Lemma `lem:obstruction`; Proposition `prop:cover` and its corollaries.
4. **Theorem C/C*:** hypotheses are (P1) and balanced games at every node (Definition
   `def:family` requires balanced games; it is used only for `v^k(∅) ≤ 0`). (P2) and nonempty
   blocks are not assumed (as in the paper). The node type is any nonempty finite type; the arc
   type is any type (so multi-arcs and infinitely many arcs are allowed; slightly stronger).
   `theoremC` adds `0 < n` because its proof picks a player `i*`; `theoremCstar` has a player
   `i*` as input. `W(∅) = W_{i*}(∅) = 0` (TU convention).
5. **Games** are arbitrary `Finset (Fin 5) → ℝ`; exactness (from `PaddingHC`) forces `v(∅) = 0`.
   No monotonicity, normalisation, bound or sign condition, and grand worths are arbitrary, as in
   the paper (l. 451–452).
6. **The checker is an independent re-implementation**, not a translation of the Python verifier.
   Differences that do not affect soundness: domination is computed by reachability (same
   relation as the verifier's Floyd–Warshall closure); witness rows `W a S U` are accepted for
   every mask `U < 32` and `E1/E2` for every `S < 32` (all such rows are valid on the cone, so the
   check is looser than the verifier's `U ≠ S` but still sound); the cone variables are keyed as
   in `famVal`. The required-case set must agree exactly with the shipped certificates (it does:
   the data build is the test).
7. **Evidence of consistency.** All 49 lemmas are machine-proved, and the whole project builds
   with standard axioms only (`BUILD_AND_AXIOMS.txt`). The lemma statements were fixed before
   the proofs were written and checked against the paper's proofs and the checker code. A model
   review of the definitions and main statements is in `STATEMENT_REVIEW.md` (verdict
   YES-WITH-STATED-GAPS).

# Minimum-dicut conflict graphs at τ = 3: summary note

Maxwell Flanagan, 26 November 2026. This note summarizes the 35-page manuscript `paper/main.pdf` (July 2026; P₉ status updated November 2026).

Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.

## Setting

Woodall's conjecture (1978) says that in every digraph the minimum size τ of a dicut equals the maximum number ν of pairwise disjoint dijoins. The smallest open case is τ = 3.

For a digraph with τ = 3, its **conflict graph** G has:

- as vertices, the arcs lying in some size-3 dicut;
- an edge between two arcs when they lie in a common size-3 dicut.

## What is known, and not ours

Gollin–Heuer–Stavropoulos (2022) give three disjoint minimum-dicut transversals. As the manuscript sets out in §3, this already shows:

- G is 3-colourable;
- ω(G) ≤ 3;
- G has no K₄, no odd wheel and no odd antihole of length ≥ 7;
- Woodall's conjecture holds on the class where minimum and inclusion-minimal dicuts coincide.

Abdi–Cornuéjols–Zlatin (2023) give a second route to that class.

## The central question

**Conjecture (perfection).** G is perfect.

By the Strong Perfect Graph Theorem and the antihole bound, this is equivalent to: *G has no induced odd hole* (Theorem 9.2 of the manuscript).

## Main results

The statuses use the manuscript's labels.

1. **Triangle Lemma (PROVED).** Every triangle of G is realized by a single minimum dicut. The proof is a median-of-down-sets construction. It rests on a linearity/modularity identity for the cut function on the down-set lattice, which refines GHS corner-closure.
2. **Odd-hole reduction (PROVED).** Suppose a τ = 3 digraph on any number of vertices has an induced C_m in its conflict graph. Then a finite, N-independent configuration P_m is feasible.
   - The proof chain is Triangle Lemma → Arc-Separation Lemma → Counting Fact (at most 2m profile-changing arcs) → Odd-hole Reduction Lemma.
   - So *P_m infeasible ⇒ no induced C_m for any N*. The converse is not claimed.
3. **No induced C₅, C₇ or C₉, for any N (computer-assisted).** P₅, P₇ and P₉ are infeasible. This also excludes the smallest odd antihole, C̄₅ ≅ C₅.
   - P₃, P₄, P₆ and P₈ are feasible, each with a checked witness.
4. **Self-contained C̄₇ exclusion (computer-assisted).** A hand reduction sends the problem to a finite profile digraph. Its minimum cut is at most 1 over all 16⁷ configurations.
5. **Parity Lemma (PROVED).** A structural hypothesis (S) on the hole-arc profiles forces m to be even. (S) holds in all 30 feasible P₆ configurations. The open case is odd m ≥ 11.
6. **Census (CHECKED).** Over all simple DAGs on at most 7 vertices:
   - ν = τ holds in all 387,034 with τ ≥ 3;
   - all conflict graphs at τ = 3 are perfect.
7. **General τ = 3 (mixed).**
   - The open case lies at ρ(3, D) ≥ 4 (PROVED from ACZ).
   - A coupling obstruction: transversal choice is coupled, so "choose then extend" fails (finite witness).
   - Partial answers to ACZ Question 8.1 at ρ = 4:
     - the pure-matroid rank-4 analogue of their key lemma is false;
     - the decomposable case reduces to rank 3.

## How the computational parts were checked

**P_m decision (`code/perfection2/`).** For each partition of ℤ_m into g-blocks, `pm_sat.py` builds a static CNF from necessary conditions indexed over a fixed universe. Every model is passed to an exact checker, which builds H_m and enumerates all its down-sets. The procedure is therefore sound and complete for P_m.

The controls for this decision are:

- **Genuine configurations are accepted.** The C₄, C₆ and C₈ realizers pass the static CNF.
- **The chord condition is what causes unsatisfiability.** Switching it off makes m = 5 and 7 satisfiable.
- **Two solvers.** Glucose 3 and CaDiCaL give the same verdicts.
- **Symmetry reduction off.** P₅ was run over all 52 partitions and P₇ over all 877.
- **Independent C brute force.** `pm_brute.c` shares no code with the SAT route. At m = 5 it visits 2,352,161,439 placements and finds 0 feasible.

**P₉ quotient.** P₉ is run over the 1,350 D₉-orbit representatives of the 21,147 partitions. `dedup_sound.py` certifies that this quotient is sound by exhausting all partitions:

- the orbit fibres are exact;
- each orbit has exactly one representative;
- profiles, heads, hole windows and chord adjacency are equivariant.

There is no symmetry-off P₉ run.

**P₉ replay (finished 16 Aug 2026; previously recorded as "pending").** `code/perfection2/p9_checked/shard-{0..3}.jsonl` was produced by the fail-closed driver `run_modular_sweep.py`. It records:

- 1,350 of 1,350 representatives INFEASIBLE;
- 0 models reaching the exact checker;
- 0 missing and 0 budget-limited records;
- partition digest b6a56e26…ca8a;
- recorded SHA-256 hashes of `pm_enum.py`, `pm_sat.py` and `run_modular_sweep.py` equal to the shipped files.

`run_modular_sweep.py aggregate` re-enumerates the quotient, checks every record against it, and returns INFEASIBLE.

**Re-runs on 26 Nov 2026.** `checks/README.md` lists each run with its timing and output. All of the following agree with the archived results:

- the P₉ aggregate;
- a fresh solve of 20 P₉ representatives, which matches the stored records field by field;
- P₅, P₆ and P₇ from scratch (Glucose and CaDiCaL);
- P₇ with symmetry off;
- the D₇/D₉ quotient certificate under `python -O`;
- the encoder control and clause-schema checks;
- the m = 5 C brute force;
- the ν = τ census of all simple DAGs on at most 7 vertices;
- the Triangle-Lemma ingredient check.

## Limits

- **The hand proofs have AI review only.** That covers the reduction lemma and the soundness of the encoder; a specialist read is needed.
- **The SAT verdicts have no DRAT/LRAT proof logs.**
- **P₉ additionally depends on the D₉ quotient certificate.**
- **The perfection conjecture is self-posed.** It remains open for odd holes of length ≥ 11.
- **Related work is not yet discussed.** The manuscript does not yet discuss Abdi–Cornuéjols–Liu–Silina (2026).

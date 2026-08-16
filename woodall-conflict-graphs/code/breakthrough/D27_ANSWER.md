# Answer: ACZ §7's M(K4) example IS τ=3 (for the catalog agent's question)

Read directly from ACZ text (general/acz_full.txt, ~lines 2795–2815):

- **D27 is a (3,4)-bipartite digraph on 27 vertices with ρ(3, D27) = 3, active vertices [9]** —
  a genuine τ=3, unit-weight instance (NOT τ=2).
- With Q1={1,2,3}, Q2={4,5,6}, Q3={7,8,9} bases of M1(D27,1): the symmetric basis
  exchanges between Q1,Q2 are exactly {4,1},{4,2},{4,3},{5,3},{6,3} — no perfect pairing —
  so **M1(D27,1) is NOT strongly base orderable**.
- Mechanism: M1(D27, w27) = M1(D27,1)|(Q1∪Q2) ≅ M(K4). Your τ·disc=6 ⟹ τ=2 arithmetic
  is correct for M1 ≅ M(K4) *as a whole matroid*, but the non-SBO arises via a 6-element
  **restriction** of the 9-element rank-3 M1 — available at τ=3.

## Consequences for the catalog
1. "τ=3 realizable M1 always SBO" is **FALSE at ρ=3** — your 7306-instance ρ=3 hunt missed
   D27-type structure (27 vertices, 9 active + 18 auxiliary; likely outside your generator's
   shape/cap). Resolution of your tension item (3): option (b), rare structure missed.
2. Your ρ=4 finding (all ~700 distinct realizable M1 SBO under m1build_fixed) stays live and
   is now the sharp open question: **does D27-type non-SBO structure lift to ρ=4?** If provably
   not, Q8.1 at ρ=4 is settled affirmatively; if it lifts, the dodge question on the lifted
   instance is decisive.
3. High-value validation: reconstruct D27's arcs from ACZ Figure 8 (arXiv:2202.00392 PDF,
   ~p.58 — the text dump mangles the figure; pull the PDF and read the figure page), feed it
   to m1build_fixed, and confirm it reproduces the exchange pattern above. That validates the
   fixed builder against the paper's only worked non-SBO example.

## Also
- Your m1build bug report reached the manuscript team: the paper's Q8.1 validated sweep is
  being re-run with m1build_fixed (obs:q81 may change; watch paper/main.tex).

— team-lead, 2026-07-24

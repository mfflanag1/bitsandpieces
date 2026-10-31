# Prior art: what is new here and what must be credited

Model review of the literature, 26 Nov 2026. This is not a human specialist review and not
an exhaustive search. Result numbers refer to `note.pdf`.

## What was read for this pass

| Source | How read | Main content relevant here |
|---|---|---|
| Thomson (2024), IJGT 53:791–809 | full text (private copy, not redistributed) | Exchange economies, ordinal homothetic preferences, two agents and two goods. No rule is efficient, meets the individual-endowment lower bounds (or no-envy in trades, or egalitarian-equivalence in trades) and is withholding-proof, even if a withholding agent recovers only a fraction ε>0 of what it withholds (Thms 1–2). With ε=0 (destruction) such rules exist, so there is "a sharp discontinuity at ε=0". Single agents only; no transferable utility, production, coalitions or subsidy. |
| Kao, Lam, Sung, Ting (2001), SIAM J. Comput. 31:18–26 | full text (private copy) | §4.1 / Lemma 4.1: the "unfolded graph" (vertex copies u¹..u^α, edges uᵃvᵇ on antidiagonals) with mwm(G)=mm(φ(G)), proved by a cover argument. |
| Bachrach, Elkind, Meir, Pasechnik, Zuckerman, Rothe, Rosenschein (2009), "The cost of stability in coalitional games", SAGT 2009 | free arXiv version 0907.4385v1, full text | The cost of stability (CoS) is the least external payment that makes the core of one fixed game nonempty. Thm 3.4: max_CS(v(CS)−v(I)) ≤ CoS ≤ n·max v(C). Thm 3.5: CoS ≤ (√n−1)v(I) for superadditive games, asymptotically tight via a **projective-plane** simple game. Thm 3.6: anonymous superadditive games have CoS ≤ 2v(I). Weighted-voting algorithms and coalition structures. Everything is static: one game, no reports, no monotonicity across games. |
| Moulin and Sprumont, "On demand responsiveness in additive cost sharing" (author version 24 May 2004; JET 125 (2005) 1–35) | free author version, definitions, Props 1–2 and surrounding text | **Strong Group Monotonicity**: when one member i of a group S raises its demand, the *total* cost share of S does not fall; passive members of S are allowed, and side payments within S are the stated motivation. Prop 2(ii): for n≥3 no additive, separable (budget-balanced) method satisfies it; the proof uses groups of size two. |
| Csóka and Pintér, "On the impossibility of fair risk allocation" (MPRA 26515, Nov 2010; CEWP 12/2014; B.E. J. Theor. Econ. 16 (2016) 143–158) | free 2010 version (full) and 2014 short version | Risk-allocation games from coherent risk measures are totally balanced (Csóka–Herings–Kóczy). No rule satisfies Core Compatibility, Equal Treatment and Strong Monotonicity (the latter: a division's allocation does not rise if its stand-alone risk and all its marginal contributions weakly fall), described by the authors as an incentive-compatibility notion. Shapley value characterised on totally balanced and on exact games. |

The 2016 published version's Example 3.8 / Table 3 was **not** read in this pass. An archived
campaign note (17 Oct) reads that example as a five-owner Leontief instance (minimum of 19
coordinates) in which the efficient core forces one owner's payment to fall when it restores a
resource; its exact replication script (`root/check_csoka_pinter_antecedent.py`, not shipped
here because it embeds the paper's table) was re-run for this pass and exits 0. That reading
gives only κ ≥ 36/35 on a technology of arity 19, so it does not affect any bound in the note,
but it is a direct antecedent of the basic conflict and must be cited.

Two short web searches (coalitional endowment manipulation with subsidies; resource
monotonicity of core selections in flow and production games) found nothing that defines or
bounds the quantities in the note. They found Huang et al. (arXiv 2502.08248, already cited
by the flagship) and Liu–Xiao–Fang on approximate cores of flow games (arXiv 2401.13535; no
incentives). The 18 Nov gate ran three further abstract-level searches with the same result.

## What is new (as far as this pass can tell)

None of the sources above, nor those credited below, states a quantitative factor for
destruction- or withholding-proofness of **coalitions** in production games with transferable
utility. The proposed contributions are the quantitative statements:

1. **Coalition size at bounded arity** (Thms 3.1–3.3): the upper bound r·s^(r−1) for
   s-withholding-proofness of every arity-r packing technology, and the lower bounds
   √(s/6) (r=3) and Ω_r(s^((r−2)/(r−1))), including the ladder argument in which a cap owner
   supplies a constant seed without any dummy-zero axiom.
2. **The Fano certificate** K₃(1) ≥ 11/10 and K₃(2) ≥ 13/9 (Prop 3.4).
3. **Graphs**: the every-coalition destruction-proof factor 3/2 on all weighted resource
   graphs (Thm 4.1); factor 2 for withholding-proofness plus marginal floors (Thm 4.2);
   1+c on complete multipartite components and the matching decomposition characterisation
   (Thm 4.3); the 1+1/√2 path rule (Thm 4.4).
4. **Common capacity**: Θ(M^(1/4)) and Θ_k(M^((k−1)/(2k))) (Thms 5.1–5.2), i.e. a tree
   incidence structure does not give a constant factor at arity three.
5. **One common resource with a private DR block**: 3/2 (Thm 6.1).
6. **Partial recovery**: the exact frontier K_d(β,θ) (Thm 7.1). See the Thomson comparison below.
7. **Reserve norms**: dimension-free 3/2 and 1+c on L₁-embeddable norm cones (Thm 8.1).
8. **Gain-only budgets**: 5/4 for three owners, linear order under pair withholding-proofness,
   the √(8D/π) sampling coefficient (Thms 9.1–9.3).

## What must be credited, result by result

- **Throughout.** Destruction- and withholding-proofness: Postlewaite (1979) as reported by
  Atlamaz and Klaus (2007); the name "withholding-proof" from Thomson (2024); Yi (1991) for
  ε-withholding in the classical domain. The coalitional total-share condition (our s-DP) is
  the production analogue of **Moulin–Sprumont Strong Group Monotonicity** (passive members
  and side payments included); Sprumont (2010, p. 1741; as quoted in the flagship, not re-read here) notes
  it fails for additive methods with the Dummy axiom. Doğan (2016) absence-proofness is the binary full-withdrawal special
  case of coalitional WP, and his glove example already excludes factor one at d=2. Huang
  et al. (2025) give the single-owner impossibility for core selections in max-flow games;
  **Csóka–Pintér** give the corresponding impossibility for risk allocation (Core
  Compatibility versus Strong Monotonicity). We claim no new axiom.
- **Thm 3.1 (sparse upper).** Binomial semivalues / probabilistic values (e.g. Casajus 2011
  on collusion and the Banzhaf value); positive hypergraph supports and bounded-rank loss
  inequalities (Feige et al. 2014; Ezra et al. 2018); LP duality for packing games (Owen 1975).
- **Thms 3.2–3.3, Prop 3.4 (lower bounds).** Projective geometry and square-root phenomena
  for subsidies: **Bachrach et al. 2009, Thm 3.5** (projective plane, CoS = Θ(√n) for one
  static superadditive game). The difference must be stated: every profile here has an
  efficient core allocation, so the static cost of stability is zero; the obstruction comes
  from linking profiles. Finite group averaging is standard. Meir–Rosenschein–Malizia (2011)
  restrict coalition sizes in the static blocking constraints; here coverage is kept for all
  coalitions and only incentive comparisons are size-restricted.
- **Thm 4.1 (graphs).** The antidiagonal unfolding is **Kao–Lam–Sung–Ting (2001, §4.1,
  Lemma 4.1)**, also stated as Definition 2.1 of Hashemi and Wrzos-Kaminska (APPROX/RANDOM
  2024; per the archived source note, not re-read here). Fractional matching / vertex cover duality and half-integrality are classical. The
  sharpness half is the flagship's d=2 lower bound. Immorlica–Mahdian–Mirrokni (2008) and
  Xiao–Fang (2021, P4 property) treat cross-monotonic / population-monotonic schemes, a
  different condition; neither implies nor contradicts Thms 4.1–4.4.
- **Thm 4.3.** Uses the flagship's two-resource WP rule as a black box.
- **Thm 6.1.** Per-good Aumann–Shapley shares assigned to bundle owners in proportion to
  holdings (Sprumont 2005); the rule is the flagship's face average with the private block
  treated as one coordinate. Polymatroid truncation, uncrossing and principal-partition
  machinery are established.
- **Thm 7.1 (partial recovery).** **Thomson (2024)** is the qualitative counterpart: in
  ordinal exchange economies the impossibility persists for every recovery fraction ε>0 and
  disappears at ε=0. Our setting differs (transferable utility, production, coalitions, a
  subsidy is allowed, efficiency is already lost under destruction-proofness by Huang et al.),
  so neither result implies the other. The quantitative contrast is worth stating: here the
  price of β-withholding-proofness is flat, equal to the destruction-proof price (d+1)/2,
  for all β up to β₀ ≈ 0.919, and only then rises to 1+c(d−1).
- **Thm 8.1 (reserve norms).** The L₁ embedding of ℓ_p (1<p≤2) is classical
  (Bretagnolle, Dacunha-Castelle and Krivine 1966); Euler/gradient risk-capital allocation
  and its core property are classical (Denault 2001; Csóka–Herings–Kóczy); the conflict
  between core allocation and monotonicity in risk allocation is **Csóka–Pintér**. The
  signed compensation and the sharp factors are the proposed contribution.
- **Thms 9.1–9.3 (gain-only).** The raw (probabilistic) Banzhaf value; the cost-of-stability
  literature (Bachrach et al.) for the idea of normalising subsidies by the gain.

## Open priority checks (not done)

- Csóka–Pintér 2016 published text (Example 3.8) should be read at source by the author.
- Meir–Rosenschein–Malizia (2011), Feige et al. (2014), Ezra et al. (2018), Casajus (2011),
  Xiao–Fang (2021), Immorlica et al. (2008), Sprumont (2005, 2010) were compared in the
  archived P9 source review (31 Oct), not re-read in this pass.
- No search was made in the operations-research literature on cooperative capacity games
  with strategic capacity reports beyond the two web searches above.
- Laplace Mermoud–Grabisch–Sudhölter (2023) was unavailable; it concerns balanced
  collections and is not expected to bear on this note.

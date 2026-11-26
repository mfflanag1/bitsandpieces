# Pilot skeleton: general statements for the tree–cycle paper

Paper: `publication_wave_2026-11-09/tree_cycle_p1_p7_anor/manuscript.tex` (line numbers below
refer to that file). Lean 4.32.1 + Mathlib, library `TreeCycle`, directory `TreeCycle/Pilot/`.

## Layout and workflow

| File | Role | Frozen? |
|---|---|---|
| `DefsCommon.lean`, `DefsTriangle.lean`, `DefsSubsidy.lean`, `DefsNetwork.lean` | definitions only, no proofs | yes (hash) |
| `L01_…` – `L58_…` | one lemma per file, proof `sorry` (L01 proved as the worked example) | statement frozen |
| `Main.lean` | the main theorems, assembled from the lemmas; no `sorry` | yes (hash) |
| `Sanity.lean` | fully proved `decide` checks: the general definitions agree with the hand-checked `q = 1,2,3` and `ℓ = 1,2,3` files; small cases of some lemma statements | yes (hash) |

* `lake build TreeCycle.Pilot.Main` builds everything (58 lemma modules plus Main); the only
  warnings are `declaration uses 'sorry'` in the 57 unproved lemma files.
* `PILOT/check_lemma.sh TreeCycle/Pilot/LNN_name.lean` checks one lemma (see the script header):
  frozen hashes, no forbidden tokens, statement equal to `PILOT/frozen/LNN_name.stmt`, module
  builds, frozen statement re-elaborates to the lemma's type in a clean file, `#print axioms` is
  within {propext, Classical.choice, Quot.sound}. `--deps-may-sorry` gives a CONDITIONAL PASS
  when the only extra axiom is `sorryAx` and it comes from unfinished upstream lemmas (listed).
  Tested: L01 passes; tampered statement, `native_decide`, a helper `axiom` and a changed
  definition file each fail; a glue proof of L22 over unfinished lemmas gets a conditional pass.
* `PILOT/MANIFEST.json`: per lemma `file, lemma_name, full_name, group, depends_on,
  difficulty_guess, hint`. Groups `common`/`triangle`/`subsidy`/`network` can run as waves.
* `PILOT/bruteforce_lemma_B1.py`: exact-arithmetic brute force of the Lean encodings for
  Lemma B.1 (part (a) on 300 random players with |X|, |Y| ≤ 3, including the sub-lemmas
  L42–L45; part (b) on paths with K = 2, 3 and |J| ≤ 3). No failures.
* The orchestrator should keep `PILOT/` and the `Defs*`/`Main`/`Sanity` files read-only for
  workers (the frozen files are mode 444; the hash file also covers `lemma_tools.py` and
  `MANIFEST.json`).

Conventions: sectors `0, 1, 2` in Lean are sectors `1, 2, 3` (players `a_t, b_t, c_t`) in the paper.
All names below live in `TriMarket.Pilot` (main theorems in `TriMarket.Pilot.Main`).

## Definitions

| Lean | Paper |
|---|---|
| `Lab q = Fin (q+1) ⊕ Fin q ⊕ Fin q`, `Lab.L s`, `Lab.O k`, `Lab.R k` | `J = {L_0} ∪ {O_s, L_s, R_s}` (l. 395–399); `O k`, `R k` are `O_(k+1)`, `R_(k+1)` |
| `triA`, `triB`, `triC`, `Mq q` | Table `tab:entries` (l. 410–418) |
| `tau q = 1/(3(q+1))`, `phi q`, `psi q` | `τ`, (`eq:witnesses`) (l. 423–431) |
| `H q` | (`eq:ideals`) (l. 600–603) |
| `Params`, `Params.ell`, `Params.o`, `Params.Feasible`, `alloc` | (`eq:simplex`) with `h` eliminated, (`eq:recursion`), (`eq:diagonal-triangle`) (l. 534–557) |
| `phiParams`, `psiParams`, `pstarParams`, `pstar` | parameters of `φ`, `ψ`; the protected allocation in the proof of `prop:rho-triangle` (l. 626–630) |
| `sumU q p` | `p(U_q)`, (`eq:unmatched`) (l. 505–508) |
| `diag J` | the diagonal matching |
| `SubsidyFeasible M H y` | feasible set of (`eq:subsidy`) (l. 1125–1128) |
| `e3`, `spec`, `subA/B/C`, `Msub ℓ`, `Psp ℓ` | (`eq:family`) and the text after it (l. 1376–1388) |
| `ystar ℓ` | "pay 1 to every player and a further 2 to the sector-1 player of each special team" (l. 1437–1438) |
| `GoodColouring`, `colWit` | colouring property and (`eq:colorwitness`) (l. 1405–1416) |
| `thrCol`, `FreeLabel` | proof device only (explicit colourings replacing the rooted incidence tree) |
| `ExchangeAt`, `MNatConcave` | (`eq:exchange`) (l. 1807–1810) on subsets of `E` |
| `maxOr0`, `gOf`, `uFirst`, `uLast`, `uInterior`, `fa` | penalised valuations (l. 1765–1773), `g(Z) = u(Z∩X, Y\Z)` and `h = f·a` (l. 1797–1826) |
| `PathMarket`, `worth`, `PIsMatching`, `PathMarket.v` | Section 2 model for the path `1—…—K`, `K = n+2` (l. 250–275) |
| `Trade`, `seller`, `buyer`, `value`, `buys`, `sells`, `PathMarket.u`, `Allowed`, `best`, `W`, `totalValue`, `tradesIn` | trading-network encoding (Section 5 l. 1058–1069; Appendix B l. 1757–1780) |
| `teamTrades`, `teamsOf` | proof devices for (b) (chains of trades) |

## Main theorems (`Main.lean`)

| Lean | Paper | Lines |
|---|---|---|
| `triangle_T_eq` | `lem:triangle`: `T = 6q+1` | 434–437 |
| `triangle_diag_optimal` | `lem:triangle`: the diagonal matching is optimal | 434–437 |
| `triangle_phi_mem`, `triangle_psi_mem` | `lem:triangle`: `φ, ψ ∈ core(M_q)` | 434–437 |
| `triangle_phi_ge` | `lem:triangle`: every coordinate of `φ` is `≥ τ` | 436 |
| `triangle_worth_le_five` | `lem:triangle`: every team has worth `≤ 5` | 437 |
| `triangle_core_max` | `prop:rho-triangle`, (`eq:ideals`): the core maxima | 598–603 |
| `triangle_target` | `prop:target`: `H_(c_(L_0)) = 1`, leximin payoff `1/(3(q+1))` | 510–513 |
| `triangle_rho_eq` | `prop:rho-triangle` and `thm:class`(b): `ρ(M_q) = 1/(2q+3)`, attained by a positive allocation | 598–605, 368–369 |
| `subsidy_T_eq`, `subsidy_core_max` | (`eq:familyvalues`): `T = 3(2ℓ+1)`, `H_i = 3` | 1389–1393 |
| `subsidy_admissible` | `prop:family`: `M^ℓ` is admissible | 1390 |
| `subsidy_value` | (`eq:familyvalues`): `s(M^ℓ) = 2ℓ` (min of (`eq:subsidy`) with floors from the true core maxima) | 1391–1393 |
| `subsidy_omega` | `prop:family`: `k = ℓ+1`, `ω(M^ℓ,P) = 2ℓ`, equality in (`eq:integral`) | 1394–1395, 1441–1444 |
| `lemma_B1_a_first`, `lemma_B1_a_last`, `lemma_B1_a_interior` | `lem:network`(a) for the three valuation types, each also after reversing all trades | 1783–1786 |
| `lemma_B1_b` | `lem:network`(b), both sentences | 1788–1792 |

## Lemmas

| File | Lemma | Paper step |
|---|---|---|
| L01 | `diag_facts` | diagonal matching (used throughout) — **proved (worked example)** |
| L02 | `diag_tight` | `lem:core`, second sentence (l. 291–293) |
| L03 | `coreMax_unique` | uniqueness of `H_i` (definition, l. 305) |
| L04 | `tri_ell_facts` | (`eq:recursion`), `l_s` nondecreasing, `l_q ≤ 1-α` (l. 567–569) |
| L05 | `tri_alloc_nonneg` | `prop:simplex` proof, nonnegativity (l. 567–572) |
| L06 | `tri_cover_weak` | `prop:simplex` proof, weak first player, `tab:weak-cover` (l. 574–580) |
| L07 | `tri_cover_strong` | `prop:simplex` proof, first player `a_(O_s)`, `tab:strong-cover` (l. 582–590) |
| L08 | `tri_diag` | diagonal worths `1`/`4`, total `6q+1` (l. 420–422); efficiency (l. 572) |
| L09 | `tri_alloc_mem_core` | `lem:triangle` (`T`) and "solutions of (`eq:simplex`) are core allocations" (l. 562–592) |
| L10 | `tri_phi_psi` | `φ`, `ψ` as parameter points |
| L11 | `tri_phi_ge` | `lem:triangle` proof, `φ ≥ τ` (l. 440–445) |
| L12 | `tri_worth_le_five` | `lem:triangle`, worth `≤ 5` (l. 437, 473) |
| L13 | `tri_core_diag` | (`eq:diagonal-triangle`) (l. 532–536) |
| L14 | `tri_weak_equal` | common payoff `α` of weak sector-1 players (l. 525–529) |
| L15 | `tri_step` | coverage of `E_s`, `N_s` (l. 538–539) |
| L16 | `tri_unmatched` | `lem:partial`(i) for `P_q` (l. 345–346, 497–508) |
| L17 | `tri_ub0` | `prop:rho-triangle`, upper bounds, sector 1 (l. 608–610) |
| L18 | `tri_ub12` | `prop:rho-triangle`, upper bounds, sectors 2–3 (l. 610–612) |
| L19–L21 | `tri_attain0/1/2` | `prop:rho-triangle`, attainment at simplex vertices (l. 614–620) |
| L22 | `tri_core_max` | (`eq:ideals`) |
| L23 | `tri_pstar_mem` | the `θ`-protected parameters satisfy (`eq:simplex`) (l. 626–631) |
| L24 | `tri_pstar_prot` | `p*` is `θ`-protected and positive (l. 631–636) |
| L25 | `tri_leximin` | `prop:target` via `lem:partial`(iii) (l. 514–519) |
| L26 | `tri_rho_upper` | `prop:rho-triangle`, best level, `lem:partial`(ii) (l. 622–625) |
| L27 | `sub_spec` | special teams disjoint, worth 5 (l. 1383–1387, 1420–1423) |
| L28 | `sub_unmatched_card` | `3m - 3ℓ` unmatched players, `k = ℓ+1` (l. 1433–1435, 1441) |
| L29 | `sub_worth_le_three` | coverage case analysis, non-special teams have worth `≤ 3` (l. 1420–1429) |
| L30 | `sub_worth_cases` | same case analysis (positive off-diagonal pair = two labels of a special team) |
| L31 | `sub_colWit_covers` | coverage by (`eq:colorwitness`) (l. 1418–1429) |
| L32 | `sub_colWit_total` | witness total `3m`, pays `3` to `(a₀,r)` (l. 1414–1416) |
| L33 | `sub_thrCol_good` | proof device: explicit good colourings (replaces the incidence tree, l. 1398–1410) |
| L34 | `sub_good_exists` | a good colouring with `κ(r) = a₀` for every `(r, a₀)` (l. 1405–1410) |
| L35 | `sub_T_eq` | `T = 3m` (l. 1430–1431) |
| L36 | `sub_core_max` | `H_i = 3` (l. 1431–1433) |
| L37 | `sub_ystar` | the protected allocation of least total (l. 1437–1440) |
| L38 | `sub_lower` | every feasible `y` has `y(N) ≥ T + 2ℓ` (l. 1433–1436) |
| L39 | `net_mnat_affine` | adding `Σ_(e∈Z) c_e` does not affect (`eq:exchange`) (l. 1811–1812) |
| L40 | `net_mnat_compl` | reversal `Z ↦ g(E\Z)` (l. 1812–1815) |
| L41 | `net_mnat_first` | sector 1 (l. 1817–1820) |
| L42 | `net_mnat_max` | sector `K` (`f ≡ 1`) (l. 1822–1837) |
| L43, L44 | `net_fa_exchange_X/Y` | interior sectors, `i ∈ X` / `i ∈ Y` (l. 1829–1843) |
| L45 | `net_identities` | `g = h + additive + constant` (l. 1822–1826) |
| L46, L47 | `net_u_le_best`, `net_u_le_best_sub` | "on every other set a player's value is at least `P` below its largest value" (l. 1774–1775, 1848–1850) |
| L48 | `net_total_le` | `lem:network`(b), first sentence (l. 1788–1790) |
| L49, L50 | `net_u_eq_of_allowed`, `net_total_eq` | values `0, w_x, w_x` on allowed sets (l. 1774) |
| L51–L55 | `net_teamsOf_matching`, `net_trades_in`, `net_chain_forward/backward`, `net_eq_biUnion` | "the trades form disjoint chains … complete teams" (l. 1845–1847) |
| L56, L57 | `net_sum_biUnion`, `net_allowed_biUnion` | a matching gives an allowed set of trades of the same value |
| L58 | `net_value_eq` | `lem:network`(b), second sentence (l. 1790–1792, 1850–1851) |

## Faithfulness notes (read these)

1. **Ranges.** The paper takes `q ≥ 1` and `ℓ ≥ 1`. The Lean statements hold for all `q, ℓ ≥ 0`
   (the extra cases are degenerate and true), so they are slightly stronger.
2. **Leximin.** `triangle_target` says every leximin point `x` (in the sense of
   `LexCore.IsLeximin`, the same as in the `q ≤ 3` files) has `x(c_(L_0)) = τ`. Existence and
   uniqueness of the leximin allocation (cited from Vazirani, Lemma 3) are not formalized.
3. **`ρ(M_q)`** is stated as: `p*` is in the core, `1/(2q+3)`-protected and positive, and no core
   allocation is `θ`-protected for `θ > 1/(2q+3)`, with `H` the vector proved to be the core
   maxima (`triangle_core_max`). This is the max in the definition of `ρ` (l. 309–312).
4. **`prop:simplex`.** Only the direction used (parameter solutions give core allocations) is
   formalized; the bijection and the dimension `4q+2` are not (not requested).
5. **Subsidy.** `subsidy_value` and `subsidy_omega` take any `H` that is the vector of core
   maxima and show `H = 3` first, so the floors are the paper's `H_i/3`. The paper's rooted
   incidence-tree colouring is replaced by explicit threshold colourings (`thrCol`, `FreeLabel`);
   this changes the proof, not the statement. `k = ℓ+1` is expressed as "`3(ℓ+1)` unmatched
   players" (one third per sector), as in the `ℓ ≤ 3` files. Remark `rem:fractional` is `ℓ = 1`
   only and stays in `SubsidyL1.lean`.
6. **Lemma B.1(a) is formalized as M♮-concavity, not as "fully substitutable".** Lean states
   (`eq:exchange`) for `g(Z) = u(Z ∩ X, Y \ Z)` and for `Z ↦ g(E \ Z)`, for the three valuation
   types (sector 1 with no purchases, `X = ∅`; sector `K` with no sales, `Y = ∅`; interior with
   disjoint `X`, `Y`), assuming `P > 0` and `w ≥ 0`. The two links to Definition C.1 of Hatfield,
   Kojima and Kominers (M♮-concave ⇒ gross substitutes, Fujishige–Yang 2003; and the
   demand correspondence `(B,S) ↦ Z` in the first paragraph of the proof) are cited, not proved.
7. **Lemma B.1(b)** is stated for every path with `K = n+2 ≥ 2` sectors through a new
   `PathMarket` model (the existing `TriMarket` is triangle-only), written to mirror Section 2
   restricted to a path. A trade is identified with the pair of players `(s, i, j)` on edge `s`.
   "Largest total value of a set of trades among players of `C`" is the `sup'` over subsets of
   `tradesIn C`. The "Application of Proposition C.2" paragraph after the lemma is not part of
   B.1 and is not formalized.
8. **Evidence that the decomposition is consistent and true.** `Main.lean` compiles from the
   lemma statements alone (so the lemmas suffice for the main theorems). `Sanity.lean` checks by
   `decide` that the general definitions reproduce the `q,ℓ = 1,2,3` matrices, `φ, ψ, H, p*`,
   `P`, `ystar`, and checks small cases of L10, L23, L27/L29 and L33. The brute force covers
   L39–L58 on small instances. The triangle lemmas L04–L26 were checked by hand against the
   paper's proofs; none is machine-checked yet.

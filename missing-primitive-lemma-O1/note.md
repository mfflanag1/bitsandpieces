# Lemma O1 for n ≤ 6: parity uniquely maximizes decision-tree size over OBDD size

Maxwell Flanagan, 26 November 2026 (results from August 2026).

Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.

## 1. Definitions

Let f : {0,1}^n → {0,1}.

- **DTsize(f)** is the number of internal (query) nodes of a smallest decision tree computing f.
- **BDD\*(f)** is the minimum, over all n! variable orders, of the number of non-terminal nodes of the reduced ordered BDD of f.
- **glue(f) = DTsize(f) / BDD\*(f)**, with glue := 0 for the two constant functions.
- ⊕_n is parity, and R_n := (2^n − 1)/(2n − 1).

## 2. What is proved

**Theorem (O1 for 3 ≤ n ≤ 6).** Let 3 ≤ n ≤ 6. Then glue(f) ≤ R_n for every f : {0,1}^n → {0,1}, and equality holds only for f = ⊕_n and f = ¬⊕_n.

The values are R_3 = 7/5, R_4 = 15/7, R_5 = 31/9 and R_6 = 63/11.

Status: **PROVED, computer-assisted.** The proof is a hand argument (§3) that consumes a short list of exhaustive computations (§4). Each computation is reproduced by two separate implementations:

- the original repository's verification-grade code;
- a standard-library re-implementation written for this folder (`checks/independent_check.py`).

The hand argument has had AI review only. A human read is still needed.

**Small n.** At n = 1 the statement holds trivially. **At n = 2 the uniqueness clause is false.** All 14 non-constant functions have DTsize = BDD\* and hence glue 1 = R_2; for example, AND₂ has DTsize 2 and BDD\* 2. The original program stated O1 "for every n". The correct range is n = 1 and n ≥ 3, and it is proved here for n ≤ 6.

## 3. Structure of the proof

The hand-proved ingredients are:

1. **Parity (Theorem 1a).** DTsize(±⊕_n) = 2^n − 1, and the OBDD of ±⊕_n has 2n − 1 nodes in every order. So glue(±⊕_n) = R_n, and R_n is strictly increasing in n.
2. **Lemma A (folklore).** DTsize(f) = 2^n − 1 if and only if f = ±⊕_n. Otherwise DTsize(f) ≤ 2^n − 2.
   - The equivalent fact, sensitivity n at every point ⟺ ±parity, is standard. No novelty is claimed.
3. **Proposition B (one-defect parity).** For n ≥ 3, f = ⊕_n ⊕ 1_{a} has DTsize 2^n − 2 and BDD\* = 3n − 4.
   - The proof is a Sieling–Wegener level count, a standard technique.
4. **Theorem C (reduction; conditional on O1 at n − 1).** Suppose f is not ±⊕_n and glue(f) ≥ R_n. Then f has the following properties:
   - all n variables are essential;
   - n ≤ B\* := BDD\*(f) ≤ 2n − 2;
   - DTsize(f) ≥ B\*·R_n.
5. **Cofactor split.** Split f at the top variable of an optimal order, with cofactors g₀ ≠ g₁. Then:
   - B\* = 1 + |N(g₀) ∪ N(g₁)|, where N is the node set in the induced order;
   - natsize(g_b) ≤ B\* − 1;
   - DTsize(f) ≤ 1 + DTsize(g₀) + DTsize(g₁).
6. **Edge isoperimetry of the cube.** This is the Harper–Bernstein–Hart inequality: cut(S) ≥ |S|(m − log₂|S|) for |S| ≤ 2^{m−1}. It is used at m = 5 only, where it gives:
   - cut ≤ 5 forces |S| ∈ {0, 1} up to complement;
   - cut ≤ 10 forces |S| ≤ 2 up to complement.

**Base cases n = 3, 4.** These are exhaustive: all 256 and all 65,536 functions, every order (computation A).

**n = 5 (Theorem D).** By Theorem C, a counterexample has 5 ≤ B\* ≤ 8 and DTsize ≥ 18, 21, 25, 28 respectively.

- **B\* ≤ 7.** The n = 4 caps F1 (computation B) bound DTsize(f) by 13, 15 and 23. Each is below its threshold.
- **B\* = 8.** The cofactor pair must be (15, ≥12) or (14, ≥13).
  - (15, ·): the 15 is ±⊕₄ (F2). Its 7 nodes fill the whole budget, so the partner is a suffix parity with DTsize ≤ 7.
  - (14, ·): DTsize 14 forces a single defect, by the savings count plus isoperimetry F4. By Proposition B that defect has BDD\* = 8 > 7. F3 confirms this exhaustively.
- **Strictness.** Equality would need 9 | B\*, which is impossible for B\* ≤ 8.

**n = 6 (Theorem E).** By Theorem C, 6 ≤ B\* ≤ 10, with thresholds DTsize ≥ 35, 41, 46, 52, 58.

- **B\* = 6..9.** The cofactors are 5-variable functions with natsize ≤ B\* − 1. The exact caps cap₅(5..8) = 8, 13, 15, 23 (computation D) give DTsize(f) ≤ 17, 27, 31, 47. Each is below its threshold.
  - The August write-up used the weaker bounds cap₅(7) ≤ 22 and cap₅(8) ≤ 25, which left margins of exactly 1. The exact caps, computed later, give more room.
- **B\* = 10.** The pair must be (31, ≥26), (30, ≥27) or (29, 28).
  - **31:** that cofactor is ±⊕₅, whose 9 nodes fill the budget. The partner is then a suffix parity with DTsize ≤ 15.
  - **30:** this is 2^5 − 2. The savings argument gives at most one monochromatic edge per direction, so cut ≤ 5, so a single defect (isoperimetry). Proposition B then gives BDD\* = 11 > 9.
  - **29:** the savings argument rules out any constant 2-subcube and allows at most two monochromatic edges per direction, so cut ≤ 10. Isoperimetry then gives exactly two defects. By the two-defect table (computation C), BDD\* ≥ 10 > 9.
- **Strictness.** Equality would need 11 | B\*, which is impossible for B\* ≤ 10.

The complete hand proofs are in the source program's `SURVIVING_PRIMITIVE.md`, §§7.1–7.1d (tag v1.0). That file is not copied here; this note restates the parts the theorem uses.

## 4. The computations and how they were checked

| | fact | original code | independent re-implementation |
|---|---|---|---|
| A | n ≤ 4: max glue = R_n, attained only by ±⊕_n (n = 3, 4); 14 maximizers at n = 2 | `counterexample4.py`, `kernel5_base.py` | `checks/independent_check.py` |
| B | n = 4. F1: BDD\* ≤ 4 / 5 / 6 ⇒ DTsize ≤ 6 / 7 / 11. F2: DTsize 15 only for ±⊕₄. F3: DTsize 14 ⇒ BDD\* = 8. F4: every S with 2 ≤ \|S\| ≤ 14 has cut ≥ 6 | `kernel5_base.py` | same |
| C | m = 5: (DTsize, BDD\*) of ⊕₅ ⊕ 1_{a,b} is (29,10), (28,10), (29,12), (29,12), (29,12) for d(a,b) = 1..5, over all 120 orders. One-defect ⊕₅ gives (30, 11). ⊕₅ has 9 nodes in every order | `two_defect.py` | same |
| D | cap₅(c) := max DTsize over 5-variable functions with natsize ≤ c: cap₅(5, 6, 7, 8) = 8, 13, 15, 23 | `verify_buckets.py` (shape-free); discovery runs `frontier5.py`, `cap5_exact.py` | same (an exact maximum, with no claimed value used for pruning) |

The cap computation covers every case. A 5-variable function either has an inessential top variable, in which case it is a 4-variable function with natsize ≤ c, or it is a pair (g₀ ≠ g₁) with |N(g₀) ∪ N(g₁)| ≤ c − 1. A pair is skipped only when 1 + DTsize(g₀) + DTsize(g₁) cannot beat the running maximum. Every remaining pair is assembled, and its exact DTsize is computed in both orientations.

Re-runs on 26 November 2026, on copies:

- `verify_o1.sh` replays the original verifiers, the checksums and the independent check. The log is `checks/verify_o1_rerun.log`.
- `checks/independent_check.py` runs in about 40 seconds and printed `ALL CHECKS PASSED`.

## 5. What is open

- **O1 for every n ≥ 7.** The route above re-enumerates cofactor pairs at each n. At n = 7 that needs caps of 6-variable functions, which this method does not reach by brute force.
- **Kernel conjecture.** Every all-essential f with BDD\* = B ≤ 2n − 2 has DTsize ≤ B·R_n. Given Theorem C, this is equivalent to O1 at n. It is checked here only through n = 6.
- **Defect-cost conjecture and pair rigidity.** These are the two statements that would give O1 for all n by induction. Both are unproved.
- **The frontier formula is false.** The formula cap_m(2j − 1) = 2^j − 1, cap_m(2j) = 3·2^{j−1} − 1 was proposed in August and is refuted by cap₅(5) = 8 and cap₅(6) = 13. The theorem above uses only the true caps.
- **The largeness-pincer metatheorem is not proved.** The source program's "largeness-pincer" metatheorem (poly(N) extensional invariants either naturalize or have easy extremizers) is a schema with computed instances. Its quantified form is open, and it is not part of this folder.
- **Prior art has not been settled by a human.** Automated searches found no statement of the exact maximum or its uniqueness. Wegener (1984, *Inform. and Control* 62:129–143) shows that exponential DT/BP gaps exist for symmetric functions. Lemma A is folklore. A human check is still needed of:
  - Knuth, TAOCP §7.1.4;
  - Wegener's 2000 monograph, chapters 2 and 4;
  - the full text of Wegener 1984.

  Knuth's exhaustive 4-variable tables may already contain the n = 4 facts.

# Three small counterexamples: SD-prenucleolus and nucleolus monotonicity

> **Prior art (found 26 Nov 2026; Max's decisions applied the same day).** Arin and Katsev (2018, Examples 14.4–14.6) work with a game h that is twice the Housman–Clark game. It is **exact**; they do not say so, and this was recomputed here.
> - The July manuscript's SD-prekernel segment on an exact game is **dropped**: Arin and Katsev (2018, Ex. 14.6, the game h; twice the Housman–Clark game, which is exact) already give an exact game whose SD-prekernel is a segment.
> - **Result 1** is a strengthening of their Ex. 14.5. There the base game is exact but the raised game is not; here both games are exact. See below for exactly what is new.
> - The manuscript's corollary "exactness does not imply SD-relevance" already follows from their Ex. 14.4.
>
> Results 2 and 3 are unaffected as far as checked.

**Status.** All three claims are **CHECKED** in exact rational arithmetic, each one certified through a published characterization:
- the SD-prenucleolus by Arin–Katsev (2014) Theorem 9;
- the nucleolus by Kohlberg (1971).

They have not been refereed.

## The results ([`note.md`](note.md))
1. **SD-prenucleolus, coalitional monotonicity, exact games, n = 4.** Raising v(134) by 1 lowers player 1 by 1/24. Both games are exact and superadditive, and neither is convex.
   - *What is new relative to Arin–Katsev (2018, Ex. 14.5).* Their example raises h(123) from 2 to 4 and SD goes (1,1,1,1) → (2,2,0,0). Their base game is exact, but the raised game is not: its core is the single point (2,2,0,0), where {1}, {2}, {1,2} and {1,2,4} are not tight (recomputed here). So it does not compare two exact games. Result 1 does: both games are exact, so **the SD-prenucleolus is not coalitionally monotonic on the class of exact games**, and Arin–Katsev's coalitional monotonicity on convex games does not extend to exact games. Nothing more is claimed; in particular n = 4 is not claimed to be minimal.
2. **SD-prenucleolus, population monotonicity, convex games.** It fails at n = 3, which is the minimal size: player 3 gets 1/2 in the subgame {2,3} and 1/3 in the full game.
3. **Nucleolus, pairwise monotonicity, permutation games, n = 4.** Raising k₄₃ from 1 to 2 lowers player 3 from 1/2 to 1/3. The SD-prenucleolus also fails on this instance (1/2 to 1/4).

Numbering: Results 2 and 3 were Results 3 and 4 in the first staging of this folder.

## What was checked (26 Nov 2026)
- **`recompute.py`.** A new program written for this folder from the published definitions; it does not reuse the manuscript's code. Standard library only, about 3 s; it writes `recompute_output.json`. It does the following:
  - enumerates core vertices exactly and checks exactness, convexity and total balancedness;
  - runs the SD recursion, Algorithm 1 of Arin–Katsev 2014;
  - finds balancing weights through minimal balanced subcollections and checks every level set;
- **Regression tests, all pass.**
  - Arin–Katsev 2014: the three-player satisfaction table, and the value SD = (3,2,2,1); (2,2,2,2) is correctly rejected.
  - Arin–Katsev 2018: Ex. 14.5, SD = (1,1,1,1) → (2,2,0,0); its base game is exact and its raised game is not (one-point core (2,2,0,0); the non-tight coalitions are listed in the output); sample points of the Ex. 14.6 prekernel segment.
  - The two-player prenucleolus.
- **Negative controls.** Perturbed SD and nucleolus points are rejected.
- **The manuscript's own verifier** (`supplement/verify_paper.py`), re-run on a scratch copy: ALL CHECKS PASSED. The lines for the three results kept here are in `archived_verifier_excerpt_2026-11-26.log`.
- **Re-run after the 26 Nov edits** (dropping the segment result and its symbolic-interval code, adding the Ex. 14.5 core check): `python3 -I -B recompute.py` passes; the certificates for the three kept results are identical to the earlier output.

## Prior-art questions the brief asked to resolve
- **Does Miquel (2009) pre-empt Result 3?** **No.** Miquel's paper never mentions the nucleolus; its only example concerns the τ-value.
- **Does the Arin 2013 working paper (IKERLANAK IL 69/13) conflict with Result 2?** It is in fact Arin and Katsev, "A monotonic core concept for convex games: the SD-prenucleolus". **There is no conflict.**
  - Its "monotonicity" is **coalitional** monotonicity: that is how the published versions state it (IJGT 2016; the 2018 chapter, Thm 14.5), and the abstract contrasts it with aggregate monotonicity.
  - Result 2 is about **population** monotonicity.
  - Caveat: the working paper's full text could not be fetched (the repository serves a CAPTCHA page), so this rests on its indexed abstract and the published versions.

## Reproduce
`python3 recompute.py` (Python ≥ 3.8, no third-party packages).

## Not included / not done
- **Lean: skipped.** The certificates mean something only through Kohlberg's criterion and Arin–Katsev Theorem 9. Formalizing the SD recursion and that theorem is more than the few days budgeted. Lean checking of the arithmetic alone would add little to two independent exact Python checks.
- **The rest of the 31-page July manuscript.** Its impossibility, exact-games-escape and circuit sections overlap with `../monotone-selector-five-players`. Its supplement is not copied: it is large, it covers those other sections, and its README contains a personal contact line.
- **Third-party papers.** None are included (Miquel 2009, Arin–Katsev 2014/2018, Iñarra–Serrano–Shimomura). They are cited only.
- **Unread items.** These were cited by the manuscript but not read: the unpublished Solymosi–Brugueras–Raghavan manuscript (on assignment games), and Dietzenbacher–Doğan (2025).

## Decisions applied (26 Nov 2026)
- Result 2 of the first staging (the SD-prekernel segment) is dropped and replaced by the credit to Arin–Katsev Ex. 14.6 above.
- Result 1 is framed as a strengthening of their Ex. 14.5.
- The folder stays separate from `../monotone-selector-five-players`.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`).
Author: Maxwell Flanagan. Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.

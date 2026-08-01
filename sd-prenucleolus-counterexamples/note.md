# Three small counterexamples for the SD-prenucleolus and the nucleolus

Maxwell Flanagan, November 2026

*Prepared with AI assistance (Anthropic Claude: Claude Fable 5, Claude Opus 5, Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol) under the author's direction; not independently refereed.*

These three examples come from an unpublished July 2026 manuscript, "Coalitional monotonicity and the core". Each one was recomputed here in exact rational arithmetic, by a program written from the published definitions (`recompute.py`). The manuscript's own verifier was also re-run.

A fourth example in that manuscript, an SD-prekernel segment on an exact game, is not included: Arin and Katsev (2018, Example 14.6) already give one (§5). Result 1 strengthens their Example 14.5; §2 states exactly what is new.

## 1. Definitions

- **Games.** A TU game is $(N,v)$ with $v(\emptyset)=0$. Its core is $C(v)=\{x: x(N)=v(N),\ x(S)\ge v(S)\}$. The game is *exact* if every $S$ is tight at some core point, and *convex* if $v(S\cup T)+v(S\cap T)\ge v(S)+v(T)$.
- **SD satisfactions.** For an efficient $x$, let $F(S;x)$ be the satisfaction vector of Arin and Katsev (2014, Algorithm 1), computed as follows.
  - Coalitions are fixed in stages, starting from per-capita satisfactions.
  - Once a set $H$ of coalitions is fixed, let $\sigma_H(S)$ be the union of the fixed coalitions inside $S$, and let $f(i,S)$ be the least fixed satisfaction of a coalition $T$ with $i\in T\subseteq S$.
  - If $\sigma_H(S)\ne S$, a coalition $S$ has candidate satisfaction $\bigl[x(S)-v(S)-\sum_{i\in\sigma_H(S)}f(i,S)\bigr]/(|S|-|\sigma_H(S)|)$.
  - If $\sigma_H(S)=S$, its candidate is $x(S)-v(S)-\sum_{i\in S}f(i,S)+\max_{i\in S}f(i,S)$.
  - At each stage, all coalitions with the least candidate are fixed at that value.
- **SD-prenucleolus.** $\mathrm{SD}(v)$ is the efficient $x$ whose sorted $F$-vector is lexicographically maximal.
- **Certification.** The tool is Arin and Katsev (2014, Theorem 9): $x=\mathrm{SD}(v)$ if and only if every lower level set $\{S\subsetneq N: F(S;x)\le\alpha\}$ is empty or balanced.
- **Nucleolus.** It is certified by Kohlberg's (1971) criterion: every upper excess set $\{S: v(S)-x(S)\ge\alpha\}$ is empty or balanced. That characterizes the prenucleolus, which for games with a nonempty core lies in the core and equals the nucleolus.
- **Monotonicity notions.**
  - *Coalitional monotonicity* (Young 1985): raising $v(T)$ alone never lowers a member of $T$.
  - *Population monotonicity*: $\theta_i(v|_S)\le\theta_i(v|_T)$ for $i\in S\subseteq T$.
  - *Pairwise monotonicity* on permutation games (Miquel 2009, Def. 2): raising one matrix entry $k_{ij}$ lowers neither $i$ nor $j$.

## 2. Result 1: SD is not coalitionally monotonic on exact games ($n=4$)

**Relation to Arin and Katsev (2018, Example 14.5).** Their example raises $h(123)$ from $2$ to $4$ in the game $h$ of §5, and the SD-prenucleolus moves from $(1,1,1,1)$ to $(2,2,0,0)$, so player 3 loses. Their base game $h$ is exact (recomputed here), but the raised game is **not**: its core is the single point $(2,2,0,0)$, at which $\{1\}$, $\{2\}$, $\{1,2\}$ and $\{1,2,4\}$ are not tight. So their example compares an exact game with a non-exact one and does not show a failure *within* the class of exact games. What is new here is exactly that: **two exact (and superadditive, non-convex) four-player games that differ only in $v(134)$, with a member of $\{1,3,4\}$ worse off under SD.** Hence the SD-prenucleolus is not coalitionally monotonic on the class of exact games, so the Arin–Katsev theorem that it is coalitionally monotonic on convex games (2016; 2018, Thm 14.5) does not extend from convex to exact games. Nothing else in Result 1 is claimed as new: the loss mechanism is of the same kind as in their example, and we do not claim that $n=4$ is minimal.

**Game.** $v(23)=1$, $v(123)=1$, $v(24)=13$, $v(124)=15$, $v(134)=14$, $v(234)=13$, $v(N)=30$, all other coalitions $0$. Let $v'=v+1\cdot e_{134}$.

**Claim.** Both games are exact and superadditive, and neither is convex. Moreover
$$\mathrm{SD}(v)=\bigl(\tfrac{53}{12},\tfrac{19}{4},\tfrac{15}{4},\tfrac{205}{12}\bigr),\qquad \mathrm{SD}(v')=\bigl(\tfrac{35}{8},\tfrac{33}{8},\tfrac{33}{8},\tfrac{139}{8}\bigr),$$
so player $1\in\{1,3,4\}$ loses $\tfrac{53}{12}-\tfrac{35}{8}=\tfrac1{24}$. **CHECKED (exact).**

**Certificate.**
- *Exactness.* The cores have 12 and 11 vertices, enumerated exactly. For every coalition $S$, the minimum of $x(S)$ over the vertices equals $v(S)$.
- *SD stages for $v$.*
  - $15/4$: $\{3\},\{2,3\},\{1,2,4\},\{1,3,4\}$, balanced by weights $\tfrac12,\tfrac14,\tfrac34,\tfrac14$.
  - $53/12$: $\{1\},\{1,3\},\{1,2,3\},\{2,4\}$.
  - $19/4$: $\{2\},\{1,2\}$.
  - $61/12$: $\{2,3,4\}$.
  - $205/12$: $\{4\},\{1,4\},\{3,4\}$.
- *SD stages for $v'$.*
  - $29/8$: $\{2,3\},\{1,2,4\},\{1,3,4\}$, with weights $\tfrac12$ each.
  - $33/8$: $\{2\},\{3\}$.
  - $35/8$: $\{1\},\{1,2\},\{1,3\},\{1,2,3\},\{2,4\}$.
  - $43/8$: $\{2,3,4\}$.
  - $139/8$: $\{4\},\{1,4\},\{3,4\}$.
- Every cumulative lower level set is balanced. The weights are in `recompute_output.json`.

## 3. Result 2: SD is not population monotonic on convex games ($n=3$, minimal)

**Game.** $v(12)=v(23)=1$, $v(N)=2$, all other coalitions $0$. This game is convex.

**Claim.**
- $\mathrm{SD}(v|_{23})=(\tfrac12,\tfrac12)$, while $\mathrm{SD}(v)=(\tfrac13,\tfrac43,\tfrac13)$. So player 3 falls from $\tfrac12$ to $\tfrac13$ when player 1 joins.
- For $n\le2$, individual rationality makes every core selection population monotonic, so $n=3$ is minimal.

**CHECKED (exact).**

**Certificate.**
- In the full game there are two stages: $\{1\},\{3\},\{1,2\},\{2,3\},\{1,3\}$ at $\tfrac13$, then $\{2\}$ at $\tfrac43$.
- The first stage is balanced by $\lambda_{1}=\lambda_{3}=\tfrac13$, $\lambda_{12}=\lambda_{23}=\tfrac12$, $\lambda_{13}=\tfrac16$.
- In the subgame, $\{2\},\{3\}$ sit at $\tfrac12$ and form a partition.

## 4. Result 3: the nucleolus is not pairwise monotonic on permutation games ($n=4$)

**Game.** Take $v(S)=\max_\pi\sum_{i\in S}k_{i\pi(i)}$ over permutations $\pi$ of $S$, for
$$K=\begin{pmatrix}0&7&0&0\\1&0&0&1\\1&0&0&0\\0&9&1&0\end{pmatrix}.$$
Raise $k_{43}$ from $1$ to $2$. Only $v(34)$ and $v(134)$ change, each rising by $1$, and $v(N)=11$ in both games.

**Claim.** Both games are totally balanced. The nucleolus moves from $(\tfrac12,\tfrac{33}4,\tfrac12,\tfrac74)$ to $(\tfrac23,\tfrac{23}3,\tfrac13,\tfrac73)$, so player 3, one of the two players named by the raised entry, falls from $\tfrac12$ to $\tfrac13$. The SD-prenucleolus moves from $(\tfrac12,\tfrac{17}2,\tfrac12,\tfrac32)$ to $(\tfrac34,\tfrac{31}4,\tfrac14,\tfrac94)$, so the same player falls to $\tfrac14$. **CHECKED (exact).**

**Certificate.**
- In both games the maximal excess is $0$, attained exactly on the partition $\{\{1,3\},\{2,4\}\}$.
- All 8 (respectively 7) cumulative upper excess sets are balanced; the weights are in `recompute_output.json`.
- The joint payoff of players 3 and 4 rises from $9/4$ to $8/3$. So the example does not violate the weaker "joint" pairwise monotonicity of Sasaki (1995).

## 5. Prior art (read 26 Nov 2026; not exhaustive)

- **Miquel (2009), *MMOR* 70:465–475.** The whole paper was read. The word "nucleolus" never appears in it, and its only worked example (Example 1, a 5×5 matrix) concerns the τ-value and the proposed merged-τ rule. **The permutation-game example of Result 3 is not in Miquel.** Miquel proves that a different core selection (the merged τ-value) is pairwise monotonic on permutation games, so Result 3 separates the nucleolus from it.
- **Arin and Katsev (2014), *MMOR* 80:307–327.** This is the source of the definition and of the characterization (Theorem 9) used above. The implementation reproduces its worked three-player satisfaction table and its value $(3,2,2,1)$. The paper treats balanced, veto and convex games and does not mention exact games or population monotonicity.
- **Arin and Katsev (2018), chapter 14 in *Game Theory in Management Accounting*, pp. 301–321.** It contains three examples on one game, $h$: $h(S)=0$ if $|S|=1$ or $S\in\{12,34\}$, $h(N)=4$, and $h(S)=2$ otherwise. This is twice the Housman–Clark game, and the recomputation here finds that **$h$ is exact**. The chapter does not say so.
  - *Example 14.6* shows that the SD-prekernel of $h$ is the segment $\{(a,a,2-a,2-a):0\le a\le2\}$ (sample points recomputed here). Since $h$ is exact and not convex, this already gives an exact game whose SD-prekernel is a segment. The July manuscript had a second instance with nonzero singletons; it adds nothing of substance and is not included.
  - *Example 14.4* shows that $h$ is not SD-relevant. With $h$ exact, this already gives the manuscript's corollary "exactness does not imply SD-relevance".
  - *Example 14.5* is discussed under Result 1 (§2).
- **Arin and Katsev (2013), IKERLANAK working paper IL 69/13, "A monotonic core concept for convex games: the SD-prenucleolus"** (the "conflicting" 2013 paper). The full text at the repository link could not be read: the site returns a verification (CAPTCHA) page to automated clients. Its abstract, as indexed, says the SD-prenucleolus "satisfies monotonicity" on convex games, contrasting it with the failure of aggregate monotonicity of the prenucleolus (Hokari 2000).
  - The published versions make the axiom explicit: **coalitional** monotonicity. These are Arin and Katsev (2016), *IJGT* 45:1013–1029, and the 2018 chapter, Theorem 14.5.
  - Result 2 concerns **population** monotonicity, so there is no conflict: on convex games the SD-prenucleolus is coalitionally monotonic but not population monotonic.
  - This resolution rests on the abstract and the published versions, not on the working paper's full text.
- **No earlier statement found for Results 2 and 3.** Short web searches were run for SD-prenucleolus population monotonicity and for the nucleolus with pairwise monotonicity on permutation games. They are not exhaustive. Some related material was cited in the manuscript but could not be read here:
  - Solymosi, Brugueras and Raghavan's unpublished manuscript, reported to prove pairwise monotonicity of the nucleolus on *assignment* games, which Result 3 does not contradict;
  - Dietzenbacher and Doğan (2025).

## References
- Arin, J., Katsev, I. (2014). The SD-prenucleolus for TU games. *Math. Methods Oper. Res.* 80, 307–327. doi:10.1007/s00186-014-0482-9
- Arin, J., Katsev, I. (2016). A monotonic core solution for convex TU games. *Int. J. Game Theory* 45, 1013–1029. doi:10.1007/s00182-015-0500-z
- Arin, J., Katsev, I. (2018). The SD-prenucleolus for TU-games: coalitional monotonicity and core stability. In Mueller, Trost (eds.), *Game Theory in Management Accounting*, Springer, 301–321. doi:10.1007/978-3-319-61603-2_14
- Housman, D., Clark, L. (1998). Core and monotonic allocation methods. *Int. J. Game Theory* 27, 611–616.
- Kohlberg, E. (1971). On the nucleolus of a characteristic function game. *SIAM J. Appl. Math.* 20, 62–66.
- Miquel, S. (2009). A pairwise-monotonic core selection for permutation games. *Math. Methods Oper. Res.* 70, 465–475. doi:10.1007/s00186-008-0281-2
- Sasaki, H. (1995). Consistency and monotonicity in assignment problems. *Int. J. Game Theory* 24, 373–397.
- Tijs, S. H., Parthasarathy, T., Potters, J. A. M., Rajendra Prasad, V. (1984). Permutation games: another class of totally balanced games. *OR Spektrum* 6, 119–123.
- Young, H. P. (1985). Monotonic solutions of cooperative games. *Int. J. Game Theory* 14, 65–72.

# A six/seven threshold for a coalition-slack carrier inequality on exact games

Maxwell Flanagan, November 2026

*Prepared with AI assistance (Anthropic Claude: Claude Opus 5.5; OpenAI Codex: gpt-5.6-sol, gpt-6-astra) under the author's direction; not independently refereed.*

## 1. Setting

A TU game on a finite player set $N$ is $v:2^N\to\mathbb R$ with $v(\emptyset)=0$.
Its core is $\mathrm{Core}(v)=\{x\in\mathbb R^N: x(N)=v(N),\ x(T)\ge v(T)\ \forall T\}$, where $x(T)=\sum_{i\in T}x_i$.
The game is **exact** (Schmeidler 1972) if every coalition $T$ is tight at some core point: $v(T)=\min_{x\in\mathrm{Core}(v)}x(T)$.

Fix a core point $\psi$ and a proper, non-singleton target $S\subsetneq N$, and put $P=N\setminus S$ and $s_\psi(T)=\psi(T)-v(T)\ge 0$. Define

$$
\gamma_S(\psi)=\min_{\emptyset\ne C\subsetneq S}\bigl[s_\psi(P\cup C)-s_\psi(C)\bigr],
\qquad
\eta_S(\psi)=\max\{x(S)-\psi(S):\ x\in\mathrm{Core}(v),\ x_i\ge\psi_i\ (i\in S)\}.
$$

So $\gamma_S$ is a "carrier" margin: how much slack the outside set $P$ carries on top of each proper part $C$ of $S$. And $\eta_S$ is the largest total gain to $S$ that a core point can give while weakly improving every member of $S$. The **carrier inequality** is

$$
\eta_S(\psi)\ \ge\ \gamma_S(\psi). \tag{CI}
$$

For one $C$ at a time, exactness gives a core point raising $x(S)$ by at least $s_\psi(P\cup C)-s_\psi(C)$: take a point tight at $P\cup C$ (Lemma 2). (CI) asks for this gain *without any member of $S$ losing*.

## 2. Results

**Theorem 1 (through six players; PROVED).** If $v$ is exact and $|N|\le 6$, then (CI) holds for every $\psi\in\mathrm{Core}(v)$ and every proper non-singleton $S$. In every dimension (CI) also holds when $|S|=2$ or $|N\setminus S|=1$.

**Theorem 2 (seven players and up; PROVED, Lean-certified for all n ≥ 7).** Let $N=\{1,\dots,7\}$, $S=\{1,2,3\}$, and
$$a=(-3,1,3,-1,2,-1,-1),\qquad b=(3,-2,0,-1,-1,-1,2),\qquad v(T)=\min\{0,a(T),b(T)\}.$$
Then $v$ is exact. Moreover:
- at $\psi=0$ we have $\gamma_S(0)=1$ and $\eta_S(0)=0$;
- at the normalized-Lmin point $\phi=a/4$ we have $\gamma_S(\phi)=3/4$ and $\eta_S(\phi)=0$. "Normalized Lmin" means $m+\mathrm{Lmin}(v-m)$, with $m_i=v(\{i\})$ and Lmin the solution of Arin and Iñarra (2001).

Adding null players preserves all of this, so (CI) fails in every dimension $n\ge 7$.

So six players is the exact dimension threshold.

**Lean.** Lean (standard axioms only, no `sorry`) proves Theorem 1 for every exact game with ≤ 6 players (existential form, equivalent to η_S ≥ γ_S since η_S is attained), the cases |S|=2 and |N∖S|=1 in every dimension, and Theorem 2 for every n ≥ 7 ((γ,η) = (1,0) at 0, (3/4,0) at padded a/4). Not formalized: (i) Lmin, hence that a/4 is the normalized-Lmin point (only the three stage bounds at n = 7; nothing for n > 7); (ii) Lemma 6 as stated (unique (4,2) orbit, cost bound 2γ), where Lean proves only the weaker weight-≥-μ fact Theorem 1 needs; (iii) the uniform splits γ/2 and γ/|S|; (iv) attainment of η_S; (v) Lemma 1's scaling, the §5 remarks, and the five-player totally-balanced strengthening. Lean names and the build are in `lean/STATEMENTS.md` and `lean/BUILD_AND_AXIOMS.txt`; build with `lake exe cache get && lake build` in `lean/`.

## 3. Proof of Theorem 2

*Exactness.* $a$, $b$ and $0$ all have total $0=v(N)$. Each satisfies $x(T)\ge v(T)$ because $v$ is their pointwise minimum, so each is a core point. At every $T$ one of them attains the minimum, so $T$ is tight at a core point.

*$\gamma_S(0)=1$.* With $s(T)=-v(T)$:

| $C$ | 1 | 2 | 3 | 12 | 13 | 23 |
|---|---|---|---|---|---|---|
| $s(C)$ | 3 | 2 | 0 | 2 | 0 | 2 |
| $s(P\cup C)$ | 4 | 3 | 1 | 3 | 1 | 3 |

*$\eta_S(0)=0$.* The coalitions $Q_1=13456$, $Q_2=457$, $Q_3=3467$ and $Q_4=567$ all have $v(Q_j)=0$, and

$$
\mathbf 1_S+\mathbf 1_{Q_1}+\mathbf 1_{Q_2}+\mathbf 1_{Q_3}+\mathbf 1_{Q_4}+e_1+2e_2=3\cdot\mathbf 1_N. \tag{N7}
$$

Let $x$ be a core point with $x_1,x_2,x_3\ge0$. Then $x(Q_j)\ge 0$ for each $j$, and $x(N)=0$. Pairing (N7) with $x$ gives a sum of nonnegative terms equal to $0$, so $x(S)=0$. The point $x=0$ is feasible, so $\eta_S(0)=0$.

*The point $\phi$.* $\phi=a/4$ is a core point, since it is the convex combination $\tfrac34\cdot 0+\tfrac14 a$. Let $s_\phi=\phi-v$. Since $a(P)=-1$, each carrier difference equals $a(P)/4+1=3/4$. Each $Q_j$ is $\phi$-tight, so pairing (N7) with $x-\phi$ gives $\eta_S(\phi)=0$.

Three Maschler stages identify $\phi$, with singleton floors $m=(-3,-2,0,-1,-1,-1,-1)$:
1. From $v(125)=0$ and efficiency, $x(3467)\le 0$. So the common gain $t$ of all seven players satisfies $-3+4t\le 0$, which gives $t\le 3/4$. Equality fixes players 3, 4, 6, 7 at $(3/4,-1/4,-1/4,-1/4)$.
2. On that face, $v(13)=v(27)=0$ give $x_1\ge-3/4$ and $x_2\ge 1/4$. Efficiency then gives $x_5\le 1/2$, a gain of at most $3/2$.
3. With $x_5=1/2$, we get $x_1+x_2=-1/2$. So the common gain $u$ of players 1 and 2 satisfies $-5+2u\le-1/2$, which gives $u\le 9/4$. Equality fixes $x_1=-3/4$ and $x_2=1/4$.

The gains of $\phi$ are $(9/4,9/4,3/4,3/4,3/2,3/4,3/4)$. Player 5's gain of $3/2$ is below $9/4$, so the stages are taken in the order of the sorted gain vector, and $\phi$ is the leximin point of the gains.

*Higher dimensions.* Extend $a$ and $b$ by zeros. A new null player $j$ has $v(\{j\})=0$. Together with $v(N_{\text{old}})=0$ and efficiency, this forces $x_j=0$. So the new core is $\mathrm{Core}(v)\times\{0\}$, and exactness, $\gamma_S$, $\eta_S$ and the Lmin point are all unchanged.

## 4. Proof of Theorem 1

Throughout, $v$ is exact, $D=\mathrm{Core}(v)-\psi$, and $s=s_\psi$. Exactness gives $s(A)=-\min_{d\in D}d(A)$.

**Lemma 1 (normalization).** The quantities $\gamma_S$ and $\eta_S$ are invariant under translating $\psi$ to $0$ (replace $v$ by $v-\psi$), and both scale linearly under $v\mapsto cv$ for $c>0$. If $\gamma_S\le 0$, (CI) is trivial because $\psi$ itself is feasible. So assume $\psi=0$ and $\gamma:=\gamma_S>0$.

**Lemma 2 (carrier lift).** For every nonempty proper $C\subset S$, a core point $z$ tight at $P\cup C$ satisfies $z(S)-\psi(S)\ge s(P\cup C)-s(C)\ge\gamma$.
*Proof.* $z(P)=v(P\cup C)-z(C)\le v(P\cup C)-v(C)$; now use efficiency.

**Lemma 3 (no two-level separator).** For every nonempty $A\subseteq S$ there is $d\in D$ with $d(S)\ge\gamma$ and $d(A)\ge\gamma$.
*Proof.* If $A\ne S$, put $C=S\setminus A$ and take $d$ tight at $P\cup C$. Then $d(A)=s(P\cup C)\ge\gamma+s(C)\ge\gamma$, and Lemma 2 gives $d(S)\ge\gamma$. If $A=S$, Lemma 2 applies directly.
Consequently no vector $w=\alpha\mathbf 1_S+\beta\mathbf 1_A$ with $\alpha,\beta\ge0$, $w\ne0$, has $w\cdot d_S<0$ on all of $K=\{d_S: d\in D,\ d(S)\ge\gamma\}$.

**Lemma 4 (two special shapes).**
- (a) If $|S|=2$, every nonnegative $w\in\mathbb R^S$ has at most two levels. Separation of the compact set $K$ from the upper orthant $(\gamma/2)\mathbf 1_S+\mathbb R^S_+$ therefore contradicts Lemma 3, so some core point raises both members of $S$ by $\gamma/2$.
- (b) If $P=\{p\}$, the point $x_i=\psi_i+\gamma/|S|$ for $i\in S$, $x_p=\psi_p-\gamma$, is a core point. The only non-obvious constraint is $T=P$. It follows from superadditivity of exact games, which gives $s(P)\ge s(P\cup C)-s(C)\ge\gamma$.

In both cases (CI) holds.

**Lemma 5 (eta dual = minimal balanced collections).** LP duality gives
$$\eta_S=\min\Bigl\{\textstyle\sum_T\lambda_T s(T)\ :\ \mathbf 1_S+\sum_T\lambda_T\mathbf 1_T+\sum_{i\in S}w_ie_i=(1+\rho)\mathbf 1_N,\ \lambda,w,\rho\ge0\Bigr\}.$$
Mass on $T=S$ or on target singletons can be moved into $w$ at no extra cost. On the resulting face, the vertices correspond exactly to minimal balanced collections containing $S$, normalized to coefficient one on $S$, with the $S$-singleton coefficients read as $w$. In particular they have at most $|N|$ members, with linearly independent incidence vectors.

**Separation step.** Suppose $\eta_S<\gamma$ and take an optimal dual vertex $(\lambda,w,\rho)$ with value $L=\eta_S$. Pairing the dual identity with $d\in D$ gives $d(S)+w\cdot d_S\le L$, so $w\cdot d_S<0$ on $K$. By Lemma 3, the vector $w$ has **at least three distinct levels**.

**Lemma 6 (rank-six three-level classification).** Let $|N|=6$ and $(|S|,|P|)\in\{(3,3),(4,2)\}$. Then the only undominated eta-dual vertex whose $w$ has three levels is, up to symmetry, the $(4,2)$ collection
$$\mathbf 1_{1234}+e_1+2e_2+\mathbf 1_{35}+\mathbf 1_{136}+2\cdot\mathbf 1_{456}=3\cdot\mathbf 1_N .$$
Its cost is $s(35)+s(136)+2s(456)\ge 2s(456)\ge 2(\gamma+s(4))\ge 2\gamma$, using the carrier inequality for $C=\{4\}$.

*Proof sketch.* The full case analysis is in the author's unpublished longer manuscript; its finite part is replayed exactly by `verify_n6_three_level_matrix_classification.py`. Let $q$ be the number of positive $w_i$ and $r$ the number of remaining columns. Independence forces some $w_i=0$, and three levels force $2\le q\le|S|-1$, so $r\le 5-q\le 3$.

Normalize the residual weights $z=\lambda/\beta$, where $\beta$ is the common degree. Then every outside trace row has $z$-height $1$, every zero-floor target row has height $h<1$, and three levels need two distinct subset-sum heights strictly below $h$.
- **$(3,3)$ split.** For $r\le3$, the full-rank binary matrices with all row heights $1$ have $z\in\{(1),(1,1),(1,1,1),(\tfrac12,\tfrac12,\tfrac12)\}$. None gives two lower heights.
- **$(4,2)$ split.** Here $q=3$ and $r\le 2$ are excluded in the same way. With $q=2$ and $r=3$, the two independent equal-subset-sum relations force $z=(\tfrac13,\tfrac13,\tfrac23)$ and $h=\tfrac23$, which reconstructs the displayed collection.

**Assembly.** For $|N|\le4$, Lemma 4 covers every case: $|S|=2$, or $|S|=3$ with $|P|=1$. For $|N|=6$, Lemma 4 leaves only the splits $(3,3)$ and $(4,2)$, and there Lemma 6 contradicts $L<\gamma$.

For $|N|=5$, the only remaining split is $(3,2)$. Add a null player to $P$: as in §3, the core becomes $\mathrm{Core}(v)\times\{0\}$, exactness is preserved, and $\gamma_S$ and $\eta_S$ are unchanged. A $(3,2)$ violation would therefore be a $(3,3)$ violation, which is excluded.

This padding step replaces the archived manuscript's appeal to a 43-orbit five-player LP computation. It was suggested by a model audit (5 Sep 2026), and that dependency is not needed for exact games. $\square$

## 5. Remarks and prior art

- **Robust, not isolated (CHECKED exactly).** For every $\kappa\ge0$ and $\theta$ with $\theta-2\kappa>1/4$ and $\kappa+\theta\le1$, the game $\min\{0,a,\kappa a+\theta b\}$ has the same Lmin point $a/4$. It has $\gamma_S=\theta-2\kappa-\tfrac14$ and $\eta_S=0$ (`verify_n7_exact_carrier_family.py`, which checks representative rational points). The core of the base game is $\mathrm{conv}\{0,a,b\}$, and all three generators are needed (`verify_n7_exact_carrier_structure.py`).
- **Scope.** (CI) is a sufficient condition for simultaneous weak improvement of $S$. It is not a characterization of coalitional monotonicity: the archive also contains an exact five-player game where Lmin is not coalitionally monotonic, which is not part of this folder.
- **Prior art (search not exhaustive).** Exact games and their cores go back to Schmeidler (1972).
  - Studený and Kratochvíl (2022, *Math. Methods Oper. Res.* 95:35–80, doi:10.1007/s00186-022-00770-4) describe the facets of the exact-game cone. The present argument does not use or re-derive that description.
  - Laplace Mermoud, Grabisch and Sudhölter (*Discrete Applied Mathematics* 2023) generate all minimal balanced collections through $n=7$ with Peleg's algorithm. Free versions: arXiv:2507.05898 and HAL halshs-04356803. Lemma 5's use of minimal balanced collections is standard; only the target-conditioned reading of the eta dual is ours.
  - Lmin is from Arin and Iñarra (2001, *IJGT*, doi:10.1007/s001820100073).
  - A focused search (Aug 2026, repeated in part Nov 2026) found no statement of $\gamma_S$, $\eta_S$, (CI) or its threshold. This is evidence, not proof, of novelty.

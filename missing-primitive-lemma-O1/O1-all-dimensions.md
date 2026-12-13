# Parity maximizes decision-tree size divided by OBDD size

> **13 December 2026.** The typeset note [paper/parity-obdd-ratio.pdf](paper/parity-obdd-ratio.pdf) now gives this proof in full, and the [Lean development](lean/) checks the theorem for all $n\ge3$. The text below is the proof as first written on 12 December. Its status line predates the Lean formalization.

**Status:** A proof for every $n$, independently read by a second AI reviewer. No computer enumeration is used in the proof. Not human-refereed or Lean-checked. The repository's previous result for $3\le n\le6$ is computer-assisted.

## Statement

For a Boolean function on $n\ge3$ variables, let $D$ be its minimum number of internal decision-tree nodes and $B$ its minimum number of nonterminal nodes in a reduced ordered binary decision diagram, over all variable orders. OBDDs have ordinary edges, not complemented edges. Define the ratio to be zero for constants. Then
$
D/B\le R_n=(2^n-1)/(2n-1),
$
with equality only for parity and its complement. For $n=1$ the only nonconstant functions are those two. For $n=2$ uniqueness fails: for example AND also has ratio one.

## Proof

**Parity and the large-budget case.** Every nontrivial subcube contains both parities, so any decision tree for parity has $2^n$ leaves. In every variable order parity has one OBDD node at the root and two at each remaining level (the two complementary parity residuals), giving $B=2n-1$. Conversely, if every cube edge is bichromatic, the value at the zero vertex determines all others by distance parity. A non-parity function therefore has a monochromatic edge. Query the other coordinates before the edge coordinate and omit the final query at the corresponding prefix: this constructs a decision tree with at most $2^n-2$ internal nodes. Consequently a non-parity function with $B\ge2n-1$ has ratio strictly below $R_n$.

**An unfolding bound.** For now all $n$ variables are essential. Take a minimum reduced OBDD for an optimal order, with unreachable nodes discarded. Every level is nonempty, and the first level has just the root. Each internal node has two distinct children at later levels or terminals. Attach to each node the leaf count of the tree obtained by unfolding that node; each terminal has count one, and each internal count is the sum of its children's. Unfolding at the root is a legal decision tree, so $D\le L-1$ if the root count is $L$.

Sweep upward through all non-root levels, keeping upper bounds $a\ge b$ on the largest and second-largest counts among **all** processed nodes (include both terminal nodes in this pool even if one was not reachable). Initially $a=b=1$.
- A level with just one node gives the new pair $(a+b,a)$: the one new count is at most $a+b$, and every old count is at most $a$.
- For any level with two or more nodes use $(a+b,a+b)$. Distinct children justify both updates even when edges skip levels.

These bounds always satisfy $b\le a\le2b$. The pair sum doubles at a wide level. At the first singleton level it grows by $3/2$, since the previous pair is equal; at any subsequent singleton it grows by at most $5/3$, since ((2a+b)/$a+b$\le5/3). The last root has count at most the pair sum, so with $s\ge1$ singleton levels among the $n-1$ non-root levels,
$
L\le2^n (3/4)$5/6$^{s-1}.
$

**A small budget cannot tie.** For $n\le B\le2n-2$ let $d=2n-1-B$, so $1\le d\le n-1$. Counting nodes by level gives $B\ge1+s+2(n-1-s)$, hence $s\ge d$. For $n\ge4$ we claim $(3/4)$5/6$^{d-1}<1-d/(2n-1)=B/(2n-1)$. At $d=1$ this follows from $3/4<1-1/(2n-1)$. At $d=n-1$ the comparison is $(3/4)$5/6$^{n-2}<n/(2n-1)$. It holds at $n=4$ since $25/48<4/7$. When $n$ increases by one, the left side shrinks by $5/6$, while the right shrinks by the factor $1-1/[n(2n+1)]>5/6$. For intermediate $d$, the exponential is convex and lies below the chord through its endpoint values, which is strictly below the indicated affine function. Thus $L<2^n B/(2n-1)$ and $D\le L-1 < B R_n$, because $B/(2n-1)<1$.

For $n=3$, only $B=3,4$ remain. At $B=3$ both non-root levels are singleton and the pair starts $(1,1)\to(2,1)\to(3,2)$, so $L\le5$ and $D/B\le4/3$. At $B=4$ at least one is singleton, so $L\le6$ and $D/B\le5/4$. Both are below $7/5$.

**Inessential variables.** Removing inessential variables leaves both optima unchanged: any representation on just the essential variables also computes the original function, and fixing unused variables, removing their tests, and reducing yields a representation on the essential variables with no greater size. For one or two essential variables the ratio is at most $1$: for two, any non-parity function has $D\le2\le B$, and parity has $D=B=3$. For $2\le m<n$, $R_m<R_n$ by direct cross multiplication of consecutive ratios. Thus inessential variables cannot supply equality for $n\ge3$. This finishes the proof.

## Verification and scope

- The proof works at arbitrary $n$; there is no finite search hypothesis. The included script (`python3 -I -B checks/check_o1_all_dimensions.py`) checks the numerical bound on every small node budget through 200 variables and exhausts all functions through three variables as a sanity check only.
- A separate reviewer checked the unfolding, skip-level edges, first singleton, large budgets, and dummy variables.
- Same definitions as the repository's [O1 note](https://github.com/mfflanag1/bitsandpieces/blob/cb1a6085a2f58d55b211e59696d73dbdabd05a4f/missing-primitive-lemma-O1/note.md). It does not cover BDDs with complemented edges, non-ordered branching programs, or other cost conventions. The older finite table can stay as a reproduction artifact. Public novelty has not been established.

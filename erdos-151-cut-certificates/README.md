# Erdős #151: cut certificates for disjoint biclique interfaces

**Status: partial theorem.** The full Erdős–Gallai clique-transversal conjecture remains open. We extend the prior single-rectangle method to cuts whose crossing edges are a union of vertex-disjoint complete bipartite graphs. The certificate rules out some such cuts in a smallest counterexample. A seven-vertex triangle-free example shows that the certificate cannot cover every cut with two interfaces.

[Proof, exact scope and sources](PROOF.md). [Erdős Problems #151](https://www.erdosproblems.com/151).

## Replay

From this directory, using Node.js:

```sh
node verify.cjs
node verify-barrier.cjs
```

The first check covers 35,600 labeled two-interface cut presentations on 4–6 vertices and 225,200 marker profiles. The second checks all 72 certificate choices on the seven-vertex limitation, including both orientations. These computations check the certificate and its limitation; they do not establish a finite cutoff for the full conjecture.

# Equitable block graphs with two anchors

This note constructs connected block graphs with clique number and standard lower bound both 7 that require exactly 10 equitable colors. It also gives explicit growing-clique examples with a ratio tending to 4/3. These extend Lauri’s shared-pendant construction; they do not resolve the universal constant question, and a tree already forces a ratio of 3/2.

Read `PROOF.md`. From the archive directory run `sha256sum -c SHA256SUMS` and `node replay.cjs` (Node.js 18+, no dependencies). The replay checks four exact-family instances, 25 explicit asymptotic-family assignments, and the seven-vertex tree; the proof itself is not a bounded search.

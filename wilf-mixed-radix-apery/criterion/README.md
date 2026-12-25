# Mixed-radix Wilf criterion

Read THEOREM.md for exact sufficient condition, proof, source theorem attribution and infinite example family. This is a restricted new criterion, not a proof of Wilf's conjecture. Independent proof review passed. Replay checks a single numerical semigroup's full Apéry set and direct Wilf inequality.

Run `sha256sum -c SHA256SUMS && node replay.cjs`.
Expected `{"m":16384,"d":1024,"phiBound":72,"Phi":72,"conductor":537018368,"genus":268771328,"WilfSurplus":"274147950592","relaxations":16760832}`.

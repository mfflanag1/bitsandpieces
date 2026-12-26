# Counting Distance Two-Range Tree Realizations

Root mathematical audit passed, Dec 26 2026. Exact FP and weighted partition-function extension of the recent source's O(n^6) decision algorithm, counting threshold #P-complete at width three, sharp maximum 2^(n-2) (n>=4). Source preprocessing is explicitly credited and used as a subroutine. No claim of a new decision result or priority. See PROOF.md.

Replay: node replay.js
Expected output: REPLAY.txt. Bounded exact regression checks the new grouped solver, signed weight sums, geometric relations, small extremum and 3-color reduction. The tiny singleton witness branch in the replay enumerates for checking; the mathematical algorithm uses standard polynomial 2SAT, and the source preprocessing is not reimplemented. The proof, not the finite checks, establishes the general theorem.

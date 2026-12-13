"use strict";
const assert = require("node:assert/strict");
// Frontier of the adversary's winning region, with strict failure threshold.
function replay(D, p, q, K, expectedPair) {
  const c = 2 * q - p;
  const initialA = (6 * q - 3 * p) * D;
  const initialB = (4 * q - 3 * p) * D;
  // Always finite for h >= 0. Any from-row h<0 is already losing.
  let F = new Int32Array(0);
  const at = (row, h) => h < 0 ? Infinity : (row[h] ?? -1);
  let pair = [], entries = 0;
  for (let r = 1; r <= K; ++r) {
    const G = new Int32Array(r * p * D);
    for (let h = 0; h < G.length; ++h) {
      let best = -1;
      for (let a = 0; a <= D; ++a) {
        const U = at(F, h + c * a), V = at(F, h - p * a);
        for (let b = 0; b <= D; ++b)
          best = Math.max(best, Math.min(U + p * b, V - c * b));
      }
      G[h] = best;
    }
    F = G;
    entries += G.length;
    if (r >= K - 1) pair.push(at(F, initialA));
  }
  assert.deepEqual(pair, expectedPair);
  assert.ok(pair[0] < initialB && pair[1] >= initialB);
  console.log(JSON.stringify({D,p,q,K,goods:3+K,initialA,initialB,frontier:pair,entries}));
}
replay(24,9,10,103,[311,312]);
replay(16,19,20,19,[357,379]);


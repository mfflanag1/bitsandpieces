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
        // U finite, V possibly +infinity. If V is infinite take b=D.
        // Otherwise the increasing and decreasing lines meet at (V-U)/(2q);
        // their minimum is maximized nearest there, clipped to [0,D].
        const b = Math.max(0, Math.min(D, Math.floor((V - U) / (2 * q))));
        best = Math.max(best, Math.min(U + p * b, V - c * b));
        if (b < D) best = Math.max(best, Math.min(U + p * (b + 1), V - c * (b + 1)));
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
// Confirm the clamped intersection formula on a finite set of lines;
// this is a unit test, distinct from the exact theorem replays.
let checked = 0;
for (let p=1;p<=6;++p) for (let q=p;q<=7;++q) for (let D=1;D<=4;++D)
for(let U=-1;U<=5;++U) for(const V of [-1,0,1,2,3,4,5,Infinity]) {
  const c=2*q-p;
  const b=Math.max(0,Math.min(D,Math.floor((V-U)/(2*q))));
  const value=x=>Math.min(U+p*x,V-c*x);
  assert.equal(Math.max(value(b),value(Math.min(D,b+1))),
               Math.max(...Array.from({length:D+1},(_,x)=>value(x))));
  ++checked;
}
console.log("intersection unit tests: " + checked);
replay(24,9,10,103,[311,312]);
replay(16,19,20,19,[357,379]);


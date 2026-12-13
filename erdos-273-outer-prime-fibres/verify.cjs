'use strict';
const assert = require('node:assert/strict');
const rows = [[13,3,1],[17,4,1],[19,4,2],[23,5,2],[29,5,2],[31,5,3],[37,6,3],[41,7,3],[43,7,3],[47,7,4],[53,8,4],[59,8,4],[61,8,4],[67,9,5],[71,9,5],[73,9,5],[79,10,5],[83,10,5],[89,10,6],[97,11,6],[101,11,6],[103,11,6],[107,12,6],[109,12,6],[113,12,7],[127,13,7],[131,13,7],[137,13,7],[139,13,7]];
function gcd(a,b){return b ? gcd(b,a%b) : a;}
function add([a,b],[c,d]){let u=a*d+b*c,v=b*d,h=gcd(u,v);return [u/h,v/h];}
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
assert.deepEqual(rows.map(r=>r[0]),Array.from({length:131},(_,i)=>i+13).filter(prime));
let s=[0n,1n];
for(const [q,a,b] of rows){
  const d=q-1-a*(b+1);
  assert(d>0);
  const u=2n**BigInt(a),v=3n**BigInt(b);
  s=add(s,[3n*v+u,2n*u*v*BigInt(d)]);
}
assert.deepEqual(s,[20394083370741863n,127901134144143360n]);
assert(6n*s[0]<s[1]);
let t=add(add([77n,96n],[1n,6n]),[1n,44n]);
assert.deepEqual(t,[349n,352n]);
const omit=[48,54,64,128,144,216,288,324,384];
let base=[77n,96n];
for(let m of omit){assert(!prime(m+1));base=add(base,[-1n,BigInt(m)]);}
assert.deepEqual(base,[3725n,5184n]);
assert.deepEqual(add(add(add(base,[13n,144n]),[1n,6n]),[1n,44n]),[56923n,57024n]);
assert.deepEqual(add([1n,3n],[253n,384n]),[127n,128n]);
console.log('29 exact rectangles; q>=11: core + rounded tail <= 56923/57024. One-prime support projection gap >= 1/128.');

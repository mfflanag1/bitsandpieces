'use strict';
const assert=require('node:assert/strict');
const fact=[1,1,2,6,24,120,720], pc=m=>{let r=0;while(m){m&=m-1;r++};return r};

function test(A,K){const n=A.length,N=1<<n;const ua=Array.from({length:N},()=>Array(K+1).fill(0));
 for(let m=1;m<N;m++){let t=pc(m),q=fact[t-1]*2**(t-1);
   for(let k=1;k<=K;k++)for(let i=0;i<n;i++)if(m&(1<<i)){let z=m^(1<<i);for(let x of A[i])ua[m][k]+=Math.max(x*q+ua[z][k-1],ua[z][k])}
 }
 let min=Infinity,op;
 function rec(m,V,P){if(!m){if(V[K]<min){min=V[K];op=P;}return;}
 let q=2**(n-pc(m)); for(let i=0;i<n;i++)if(m&(1<<i)){const W=V.map((v,k)=>k===0?0:A[i].reduce((t,x)=>t+Math.max(v,x*q+V[k-1]),0)); rec(m^(1<<i),W,[i,...P]);}}
 rec(N-1,Array(K+1).fill(0),[]);
 return {A,K,min,U:ua[N-1][K],f:fact[n],op};
}

const A=[[12,8],[10,14],[14,8],[11,11]], K=2;
const r=test(A,K);
assert.equal(r.min,380);
assert.equal(r.U,9376);
assert.equal(r.f,24);
function vector(A,perm){
 let v=[0,0,0],scale=1;
 for(const i of [...perm].reverse()){
  v=v.map((s,k)=>k===0?0:A[i].reduce((z,x)=>z+Math.max(s,scale*x+v[k-1]),0));
  scale*=2;
 }
 return v.slice(1);
}
assert.deepEqual(vector(A,[0,1,2]),[100,190]);
assert.deepEqual(vector(A,[1,0,2]),[102,188]);
for(const p of [[3,0,1,2],[3,1,0,2]])assert.equal(vector(A,p)[1],380);
assert.equal(380/32,95/8);
assert.equal(9376/768,293/24);
assert(189/16<95/8);
console.log({fixedOrderCases:24,knownWorst:"95/8",uniformUnknown:"293/24",obliviousUpper:"189/16"});

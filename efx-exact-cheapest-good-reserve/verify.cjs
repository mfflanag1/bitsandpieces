'use strict';
const assert=require('node:assert/strict');
const ceil=(x,y)=>Math.floor((x+y-1)/y);
const sum=x=>x.reduce((a,b)=>a+b,0);
const dot=(a,b)=>sum(b.map((x,i)=>x*a[i]));
function solve(v,B){
 const n=v.length;
 const h=v.map(w=>B.map(b=>dot(w.slice(1),b))), L=h.map((r,i)=>r[i]);
 const c=h.map((r,i)=>r.map(z=>ceil(z-L[i]-v[i][0],v[i][0])));
 const a=h.map((r,i)=>r.map((z,j)=>sum(B[j])?Math.max(0,ceil(z-L[i]-Math.min(...v[i].slice(1).filter((_,g)=>B[j][g])),v[i][0])):0));
 let x=Array(n).fill(0);
 for(let phases=1;phases<=n+1;phases++){
  const J=x.map(z=>z>0);
  x=x.map((z,i)=>Math.max(z,...a[i].filter((_,j)=>!J[j])));
  for(let l=1;l<n;l++)x=x.map((z,i)=>Math.max(z,...x.map((q,j)=>J[j]?q+c[i][j]:0)));
  if(x.every((z,i)=>!z||J[i]))return {x,phases};
 }throw Error('phases');
}
function efx(v,B,x){
 return v.every((r,i)=>B.every((b,j)=>{
  const own=dot(r,[x[i],...B[i]]), target=[x[j],...b];
  return target.every((m,g)=>!m||own>=dot(r,target.map((a,h)=>a-(g===h?1:0))));
 }));
}
function* vec(n,k){if(n===1){yield [k];return;}for(let i=0;i<=k;i++)for(const r of vec(n-1,k-i))yield [i,...r];}
function low(v,L,sgn){let j=0;for(let i=1;i<L.length;i++)if(sgn*(L[i]*v[j][0]-L[j]*v[i][0])>0)j=i;return j;}
let ncases=0,nvec=0,nextra=0,maxph=0,fixture;
function test(v,B){
 const {x,phases}=solve(v,B),K=sum(x), L=v.map((r,i)=>dot(r.slice(1),B[i]));
 const j=low(v,L,1);
 const cap=sum(v.map((r,i)=>Math.max(0,ceil(L[j]*r[0]-(L[i]+r[0])*v[j][0],v[j][0]*r[0]))));
 assert(efx(v,B,x)&&K<=cap);
 for(let k=0;k<=K+2;k++){
  let some=false;
  for(const y of vec(v.length,k)){
    nvec++;
    if(efx(v,B,y)){some=true;assert(x.every((a,i)=>a<=y[i]));}
  }
  assert.equal(some,k>=K);
 }
 let y=x.slice();
 for(let k=0;k<13;k++){
  y[low(v,L.map((z,i)=>z+y[i]*v[i][0]),-1)]++;
  assert(efx(v,B,y));nextra++;
 }
 if(phases>maxph){maxph=phases;fixture={v,B,x};}
 ncases++;
 return [K,cap];
}
assert.deepEqual(test([[1,5,1],[1,3,2]],[[2,0],[0,1]]),[1,7]);
assert.deepEqual(test([[1,10,1],[1,3,5]],[[3,0],[0,1]]),[1,24]);
assert.deepEqual(solve([[1,10,1,1],[1,5,4,1],[1,1,3,2]],[[2,0,0],[0,1,0],[0,0,1]]),{x:[0,1,1],phases:3});
test([[1,10,1,1],[1,5,4,1],[1,1,3,2]],[[2,0,0],[0,1,0],[0,0,1]]);
let seed=427031;
const rng=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k;};
for(let b=0;b<400;b++){
 const n=2+rng(3),t=1+rng(3);
 const v=Array.from({length:n},()=>{const base=1+rng(3);return [base,...Array.from({length:t},()=>base+rng(5))];});
 const B=Array.from({length:n},()=>Array(t).fill(0));
 for(let g=0;g<t;g++){
  const j=low(v,v.map(r=>r[g+1]),1);
  const W=v.map((r,i)=>r[g+1]*v[j][0]===v[j][g+1]*r[0]?i:-1).filter(i=>i>=0);
  let copies=rng(3);while(copies-->0)B[W[rng(W.length)]][g]++;
 }
 test(v,B);
}
console.log(JSON.stringify({ncases,nvec,nextra,maxph,fixture}));

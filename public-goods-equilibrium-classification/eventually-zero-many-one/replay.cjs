"use strict";
const assert=require("node:assert/strict");
function bits(n){return Array.from({length:2**n},(_,i)=>Array.from({length:n},(_,j)=>(i>>j)&1));}
function guardBranch(T,branch,b,L,extra){
  let rows=[];
  for(const [s,t] of bits(2)){
    if(branch==="difference"){
      const reader=T(b*t);
      if(t===T(b*s+L*reader)&&s===T(b*t+extra))rows.push([s,t,reader]);
    }else{
      const leaves=T(t),n=T(s+t);
      if(t===T(s+n+(L-1)*leaves)&&s===T(t+n+extra))rows.push([s,t,leaves,n]);
    }
  }
  return rows;
}
function build(O,C,V,branch,b,L,assign){
 const N=O.at(-1),T=k=>Number(O.includes(k)),Q=Math.max(N+1,3);
 const adj=[],profile=[];
 function vert(x){const i=adj.length;adj.push(new Set());profile.push(x);return i;}
 function link(A,B){for(const a of A)for(const c of B){assert.notEqual(a,c);adj[a].add(c);adj[c].add(a);}}
 const A=Array.from({length:V},(_,i)=>Array.from({length:b},()=>vert(assign[i]))), neg=Array(V).fill(0);
 for(const clause of C){
  const S=Array.from({length:b},()=>vert(0)),Y=Array.from({length:b},()=>vert(1));
  link(S,Y);
  if(branch==="difference"){
   for(let j=0;j<L;++j)link([vert(0)],Y);
  }else{
   assert.equal(b,1);
   link([vert(0)],[...S,...Y]);
   for(let j=1;j<L;++j)link([vert(0)],Y);
  }
  for(let j=b;j<N;++j)link([vert(1)],S);
  for(const lit of clause){
    const i=Math.abs(lit)-1;
    if(lit>0)link(A[i],S);
    else {link([vert(1-assign[i])],[...A[i],...S]);++neg[i];}
  }
 }
 for(let i=0;i<V;++i)for(let j=neg[i];j<Q;++j)link([vert(1-assign[i])],A[i]);
 const eq=profile.every((x,i)=>x===T([...adj[i]].reduce((u,v)=>u+profile[v],0)));
 return {eq,N:adj.length,maxDegree:Math.max(...adj.map(x=>x.size)),profile};
}
const fixtures=[
 {O:[0,1,3],branch:"difference",b:2,L:1},
 {O:[0,2,3],branch:"difference",b:1,L:2},
 {O:[0,3,7],branch:"difference",b:4,L:3},
 {O:[0,4,6,10],branch:"difference",b:2,L:4},
 {O:[0,3],branch:"progression",b:1,L:3},
 {O:[0,4,8],branch:"progression",b:1,L:4},
 {O:[0,7,14,21],branch:"progression",b:1,L:7}
];
let cases=0,graphs=0;
for(const {O,branch,b,L} of fixtures){
 const T=k=>Number(O.includes(k)),r=O.at(-1);
 for(let extra=0;extra<=r+3*b+2;++extra){
  const rows=guardBranch(T,branch,b,L,extra);
  assert.deepEqual(rows, T(b+extra)===0?[branch==="difference"?[0,1,0]:[0,1,0,0]]:[]);
  ++cases;
 }
 const formulas=[
  {V:3,C:[[1,-2,3],[-1,2],[-3]]},
  {V:1,C:[[1],[-1]]},
  {V:1,C:[[]]},
  {V:2,C:[[1],[-1,2],[-2,1]]}
 ];
 for(const {V,C} of formulas)for(const a of bits(V)){
  const expected=C.every(c=>c.some(l=>l>0?a[l-1]:!a[-l-1]));
  const got=build(O,C,V,branch,b,L,a);
  assert.equal(got.eq,expected);
  if(got.eq)assert.ok(got.profile.some(Boolean));
  const Q=Math.max(r+1,3);
  const bound=branch==="difference"?Math.max(Q+3*b,2*b,r+3*b,b+L):Math.max(Q+3,r+4,L+1,2);
  assert.ok(got.maxDegree<=bound);++graphs;
 }
}
let shifts=0;
for(let r=4;r<=20;r+=2){
 const T=k=>Number(k<=r&&k%2===0);
 for(const v of [0,1]){
  const ok=bits(4).filter(([a,b,c,d])=>a===T(b+d+v)&&b===T(a+c+v)&&c===T(b+d)&&d===T(c+a));
  assert.deepEqual(ok,[v?[1,1,0,0]:[1,1,1,1]]);++shifts;
 }
}
console.log(JSON.stringify({neutralRows:cases,graphAssignments:graphs,priorShiftRows:shifts,patterns:fixtures.length}));

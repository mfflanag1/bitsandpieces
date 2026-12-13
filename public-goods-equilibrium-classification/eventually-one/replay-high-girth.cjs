'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
const sum=a=>a.reduce((s,x)=>s+x,0);
const T=k=>Number(k!==1);
function graph(){
 const A=[], W=[];
 return {A,W,add(x){A.push([]);W.push(x);return A.length-1;},link(i,j){assert(i!==j&&!A[i].includes(j));A[i].push(j);A[j].push(i);}};
}
const ok=(A,X,F)=>X.every((x,i)=>x===F(sum(A[i].map(j=>X[j]))));
function girth(A){
 let best=Infinity;
 for(let start=0;start<A.length;start++){
  const D=new Int32Array(A.length).fill(-1),P=new Int32Array(A.length).fill(-1),Q=[start];
  D[start]=0;
  for(let t=0;t<Q.length;t++){
   const i=Q[t];for(const j of A[i]){
    if(D[j]<0){D[j]=D[i]+1;P[j]=i;Q.push(j);}
    else if(P[i]!==j&&P[j]!==i)best=Math.min(best,D[i]+D[j]+1);
   }
  }
 }
 return best;
}
function base(F,x,g){
 const G=graph(), V=x.map(()=>[]), occur=[];
 function pin(v){
  const C=seq(g).map(()=>G.add(1));
  for(const i of seq(g))G.link(C[i],C[(i+1)%g]); 
  for(const i of C.slice(1)){G.link(i,G.add(0));G.link(i,G.add(0));}
  G.link(v,C[0]);
 }
 for(const f of F){
  const ori=f.map(j=>G.add(x[j])), amo=f.map(j=>G.add(x[j]));
  occur.push({ori,amo});
  for(let k=0;k<3;k++){V[f[k]].push(ori[k],amo[k]);pin(amo[k]);}
  const c=G.add(1);G.link(c,G.add(0));pin(c);
  for(const v of ori)G.link(c,v);
  const s=G.add(0),t=G.add(0),u=G.add(1);
  G.link(s,t);G.link(t,u);for(const v of amo)G.link(s,v);
 }
 for(let j=0;j<x.length;j++){
  const list=V[j];assert(!list.length||list.length>=2);
  for(let i=1;i<list.length;i++){
   let prev=list[i-1];for(let h=1;h<g;h++){const k=G.add(x[j]);G.link(prev,k);pin(k);prev=k;}
   G.link(prev,list[i]);
  }
 }
 assert(Math.max(...G.A.map(r=>r.length))<=5);
 return {...G,occur,V};
}
function shared(G,a,s,H){
 const Q=graph(), W=seq(H).map(()=>G.W.map(v=>seq(a).map(()=>Q.add(v))));
 for(const C of W)for(const i of seq(G.A.length))for(const j of G.A[i])if(i<j)
  for(const v of C[i])for(const u of C[j])Q.link(v,u);
 const R=seq(s).map(()=>Q.add(1));
 for(const v of W.flat(2))for(const r of R)Q.link(v,r);
 return {...Q,copies:W,switches:R};
}
const F=[[0,1,2],[1,2,3],[0,3,4]], yes=[0,1,0,0,1];
const fixtures=[];
for(const [z,s,a,F0] of [
 [3,2,1,k=>Number(k===2||k>=4)],
 [5,3,2,k=>Number(k===3||k>=6)]
]){
 const g=z+1,H=z+1;assert.equal(F0(0),0);assert.equal(F0(a),0);
 assert.deepEqual(seq(6).map(k=>F0(s+a*k)),[1,0,1,1,1,1]);
 const G=base(F,yes,g), v=girth(G.A);assert.equal(v,g);
 assert(ok(G.A,G.W,T));
 const Q=shared(G,a,s,H);
 assert(ok(Q.A,Q.W,F0));assert(ok(Q.A,Q.W.map(()=>0),F0));
 // Independently project each satisfying on-state and test old graph equations.
 for(const C of Q.copies){
  const data=C.map(L=>{assert(L.every(v=>Q.W[v]===Q.W[L[0]]));return Q.W[L[0]];});
  assert(ok(G.A,data,T));
  assert.deepEqual(G.V.map(L=>{assert(L.every(v=>data[v]===data[L[0]]));return data[L[0]];}),yes);
  assert(G.occur.every(({ori,amo})=>sum(ori.map(v=>data[v]))===1&&ori.every((v,i)=>data[v]===data[amo[i]])));
 }
 // Exhaustive off-phase control for a separate g-cycle: any nonzero
 // validating pattern has ≥g occupied blocks and would activate the switch.
 let candidates=0;
 for(let m=0;m<2**g;m++){
  const x=seq(g).map(i=>(m>>i)&1);
  if(x.every((u,i)=>u===F0(a*(x[(i+g-1)%g]+x[(i+1)%g])))){
   candidates++;
   if(m){assert(sum(x)>=g);assert.equal(F0(a*sum(x)),1);}
  }
 }
 assert.equal(candidates,1+F0(2*a));
 fixtures.push({z,s,a,girth:v,degree:Math.max(...G.A.map(r=>r.length)),base:G.A.length,lift:Q.A.length,offCycleStates:2**g});
}
const noF=seq(4).map(i=>seq(4).filter(j=>i!==j));
for(let m=0;m<16;m++)assert(!noF.every(r=>sum(r.map(i=>(m>>i)&1))===1));
const no=base(noF,[0,0,0,0],4);
assert.equal(girth(no.A),4);
console.log({fixtures,negativeFormulaAssignments:16,negativeBase:no.A.length});

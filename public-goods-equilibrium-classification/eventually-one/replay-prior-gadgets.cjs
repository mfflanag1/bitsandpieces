'use strict';
const assert=require('node:assert/strict');
const bits=(k,n)=>Array.from({length:n},(_,i)=>(k>>i)&1);
const sum=a=>a.reduce((s,x)=>s+x,0), seq=n=>Array.from({length:n},(_,i)=>i);
const T=k=>Number(k!==1);
const graph=()=>{const A=[], W=[];return {A,W,add(x){A.push([]);W.push(x);return A.length-1;},link(a,b){assert(a!==b&&!A[a].includes(b));A[a].push(b);A[b].push(a);}}};
const valid=(A,X,F=T)=>X.every((v,i)=>v===F(sum(A[i].map(j=>X[j]))));
const local=(A,pinned)=>{const m=A.length,n=Object.keys(pinned).length, keys=seq(m).filter(i=>!(i in pinned));let z=[];
 for(let k=0;k<2**keys.length;k++){let X=[];const y=bits(k,keys.length);for(const i of seq(m))X[i]=(i in pinned)?pinned[i]:y[keys.indexOf(i)];
 if(keys.every(i=>X[i]===T(sum(A[i].map(j=>X[j])))))z.push(X);}
 return z;
};
let localChecks=0;
for(let k=0;k<8;k++){
 const x=bits(k,3),p=Object.fromEntries(x.map((v,i)=>[i,v]));
 const A=[[3],[3],[3],[0,1,2,4],[3,5],[4]], B=[[3],[3],[3],[0,1,2,4,5],[3],[3]];
 assert.equal(local(A,p).length,Number(sum(x)<=1));
 assert.equal(local(B,{...p,5:1}).length,Number(sum(x)>=1));localChecks+=2;
}
for(let q=0;q<2;q++){
 const A=[[1,2,7],[0,2,3,4],[0,1,5,6],[1],[1],[2],[2],[0]];
 assert.deepEqual(local(A,{7:q}),[[1,1,1,0,0,0,0,q]]);localChecks++;
}
for(let n=2;n<=9;n++){
 const A=seq(n).map(i=>[...(i>0?[i-1]:[]),...(i+1<n?[i+1]:[]),n]);A.push([]);
 assert.deepEqual(local(A,{[n]:1}),[Array(n).fill(0).concat(1),Array(n).fill(1).concat(1)]);
 localChecks++;
}
function construct(F,x){
 const G=graph(),byVar=x.map(()=>[]);
 function port(v){const a=G.add(1),b=G.add(1),c=G.add(1);G.link(a,b);G.link(a,c);G.link(b,c);G.link(a,v);
 for(const d of [b,b,c,c])G.link(d,G.add(0));}
 for(const C of F){
  const o=C.map(j=>{const v=G.add(x[j]);byVar[j].push(v);return v;});
  const clause=G.add(1);port(clause);G.link(clause,G.add(0));
  const s=G.add(0),t=G.add(0),u=G.add(1);G.link(s,t);G.link(t,u);
  for(const j of o){G.link(j,clause);G.link(j,s);}
 }
 for(let i=0;i<x.length;i++){
  const L=byVar[i];
  if(L.length===1){const v=G.add(x[i]);L.push(v);port(v);}
  for(let j=1;j<L.length;j++)G.link(L[j-1],L[j]);
 }
 assert(Math.max(...G.A.map(a=>a.length))<=5);
 return G;
}
const yesF=[[0,1,2],[1,2,3],[0,3,4]];
// The published chosen witness uses exactly one true per clause.
const yes=[0,1,0,0,1], base=construct(yesF,yes);
assert(yesF.every(a=>sum(a.map(i=>yes[i]))===1));
assert(valid(base.A,base.W));
const noF=[0,1,2,3].map(i=>seq(4).filter(j=>j!==i));
assert(seq(16).every(n=>!noF.every(r=>sum(r.map(i=>bits(n,4)[i]))===1)));
function transformed(G,a,nCopies,s,H,kind){
 const Q=graph(), V=[];
 for(let j=0;j<nCopies;j++)V.push(G.W.map(v=>seq(a).map(()=>Q.add(v))));
 for(const W of V)for(let i=0;i<G.A.length;i++)for(const j of G.A[i])if(i<j)
 for(const v of W[i])for(const u of W[j])Q.link(v,u);
 if(kind==='shared'){
  const R=seq(s).map(()=>Q.add(1));for(const z of V.flat(2))for(const v of R)Q.link(z,v);
 }
 if(kind==='guard'){
  const R=V[0].map(()=>seq(s).map(()=>Q.add(1))),D=V[0].map(()=>seq(H).map(()=>Q.add(1)));
  for(let i=0;i<R.length;i++){for(const r of R[i])for(const j of V[0][i].concat(D[i]))Q.link(r,j);
   for(let j=i+1;j<D.length;j++)for(const v of D[i])for(const w of D[j])Q.link(v,w);}
 }
 return Q;
}
const blow=transformed(base,3,1,0,0,'none');
assert(valid(blow.A,blow.W,k=>Number(k!==3)));
const S=k=>Number(k===6||k>=8), shared=transformed(base,1,8,6,0,'shared');
assert(valid(shared.A,shared.W,S));assert(valid(shared.A,shared.W.map(()=>0),S));
const H=k=>Number(k===1||k>=3),guard=transformed(base,1,1,1,3,'guard');
assert(valid(guard.A,guard.W,H));assert(valid(guard.A,guard.W.map(()=>0),H));
let guardStates=0;
for(const A of [[[],[]],[[1],[0]]]){
 let count=0;
 for(let j=0;j<64;j++){
  const [x0,x1,r0,r1,d0,d1]=bits(j,6),x=[x0,x1],r=[r0,r1],d=[d0,d1];guardStates++;
  if(!seq(2).every(i=>x[i]===H(r[i]+sum(A[i].map(k=>x[k])))&&r[i]===H(x[i]+3*d[i])&&d[i]===H(r[i]+3*d[1-i])))continue;
  if(j!==0){assert(d0===1&&d1===1&&r0===1&&r1===1);assert(valid(A,x));count++;}
 }
 assert.equal(count,seq(4).filter(j=>valid(A,bits(j,2))).length);
}
console.log({localChecks,baseVertices:base.A.length,baseDegree:Math.max(...base.A.map(x=>x.length)),scaledVertices:blow.A.length,sharedVertices:shared.A.length,guardVertices:guard.A.length,guardStates,negativeTruthAssignments:16});

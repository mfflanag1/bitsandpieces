'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i), sum=a=>a.reduce((s,x)=>s+x,0), T=w=>k=>Number(w[k%3]);
function G(){ const A=[],X=[];return {A,X,add(x){A.push([]);X.push(x);return A.length-1},edge(v,w){assert(v!==w&&!A[v].includes(w));A[v].push(w);A[w].push(v);}}; }
const ok=(g,w,x=g.X)=>x.every((a,i)=>a===T(w)(sum(g.A[i].map(j=>x[j]))));
const deg=g=>Math.max(...g.A.map(a=>a.length));
const leaf=(g,h,x)=>g.edge(h,g.add(x));
function clone(g,r){
 const h=G(), B=g.X.map(x=>seq(r).map(()=>h.add(x)));
 for(let i=0;i<g.A.length;i++)for(const j of g.A[i])if(i<j)
 for(const x of B[i])for(const y of B[j])h.edge(x,y);
 return h;
}
function force101(g,h){
 const p=g.add(1),q=g.add(1);g.edge(h,p);g.edge(h,q);g.edge(p,q);
 for(const x of [p,q])for(let i=0;i<2;i++)leaf(g,x,0);
}
function pin101(g,v){let a=g.add(1);g.edge(v,a);force101(g,a);}
function exact101(F,x){
 const g=G(), occurrences=x.map(()=>[]);
 for(const f of F){
  const V=f.map(i=>{const v=g.add(x[i]);occurrences[i].push(v);return v;});
  const c=g.add(1);pin101(g,c);leaf(g,c,0);for(const v of V)g.edge(c,v);
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
   const t0=1-g.X[V[i]]-g.X[V[j]],s=g.add(0),t=g.add(t0);
   g.edge(s,t);g.edge(s,V[i]);g.edge(s,V[j]);leaf(g,t,1-t0);
  }
 }
 for(const X of occurrences)if(X.length){
  if(X.length===1){const q=g.add(g.X[X[0]]);pin101(g,q);X.push(q);}
  for(let j=1;j<X.length;j++)g.edge(X[j-1],X[j]);
 }
 return g;
}
function to110(g){for(const i of seq(g.A.length))leaf(g,i,1);return g;}
function to011(g,p){
 while(g.A.length%p===0)g.add(1);
 const C=seq(g.A.length).map(i=>{let r=g.add(1),d=g.add(1);g.edge(i,r);g.edge(r,d);return d;});
 for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++)g.edge(C[i],C[j]);return g;
}
function exact010(F,x){
 const g=G(),Z=x.length,L=Array.from({length:Z+1},()=>[]);
 function R(I){
  const s=g.add(0),t=g.add(0);g.edge(s,t);leaf(g,t,0);leaf(g,t,0);
  for(const i of I){const v=g.add(i===Z?1:x[i]);L[i].push(v);leaf(g,v,g.X[v]);g.edge(s,v);}
 }
 for(let i=0;i<Z;i++)R([i,Z,Z]);
 for(const f of F){
  R([...f,Z]);for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)R([f[i],f[j],Z,Z]);
 }
 for(const V of L)for(let i=1;i<V.length;i++){
  const s=g.add(0),t=g.add(0);g.edge(s,t);leaf(g,t,0);leaf(g,t,0);g.edge(s,V[i-1]);g.edge(s,V[i]);
 }
 return g;
}
function fromNAE(F,x){
 const g=G(),V=x.map(y=>{const v=g.add(y);leaf(g,v,1-y);return v;});
 for(const f of F)for(let i=0;i<3;i++){
  const c=g.add(1);force101(g,c);
  for(let j=0;j<2;j++){const p=g.add(1);force101(g,p);leaf(g,p,0);g.edge(c,p);}
  for(const b of f)g.edge(c,V[b]);
 }
 assert(g.A.every(a=>a.length%3===1));return g;
}
const F=[[0,1,2],[0,2,3]], x=[0,1,0,1];assert(F.every(c=>sum(c.map(j=>x[j]))===1));
const a=exact101(F,x);assert(ok(a,'101'));assert(deg(a)<=5);const sz101=a.A.length;
const b=to110(a);assert(ok(b,'110'));assert(deg(b)<=6);const sz110=b.A.length;
const c=to011(b,3);assert(ok(c,'011'));assert(ok(c,'011',c.X.map(()=>0)));
const d=exact010(F,x);assert(ok(d,'010'));assert(deg(d)<=5);assert(ok(d,'010',d.X.map(()=>0)));
const e=clone(d,2);assert(ok(e,'001'));assert(deg(e)<=10);assert(ok(e,'001',e.X.map(()=>0)));
const f=fromNAE(F,x);assert(ok(f,'101'));assert(ok(f,'100',f.X.map(x=>1-x)));
const Fano=[[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
assert(seq(128).every(m=>Fano.some(L=>[0,3].includes(sum(L.map(j=>(m>>j)&1))))));
const D=G();for(let i=0;i<4;i++)D.add(0);for(const [i,j] of [[0,1],[0,2],[0,3],[1,2],[1,3]])D.edge(i,j);
assert(seq(16).filter(m=>ok(D,'001',seq(4).map(j=>(m>>j)&1))).join()==='0');
let localPatterns=0;
for(let p=3;p<=13;p++){
 const B=G(); const v=B.add(0);pin101(B,v);
 for(let x=0;x<2;x++)for(let m=0;m<2**(B.A.length-1);m++){
  const y=[x,...seq(B.A.length-1).map(j=>(m>>j)&1)];
  if(y.slice(1).every((z,k)=>z===Number(sum(B.A[k+1].map(i=>y[i]))%p!==1)))assert.equal(y[1],1);
 }
 localPatterns++;
}
console.log({witnessVertices:{'100':f.A.length,'101':sz101,'110':sz110,'011':c.A.length,'010':d.A.length,'001':e.A.length},negativeNAEAssignments:128,diamondProfiles:16,localPeriods:localPatterns});

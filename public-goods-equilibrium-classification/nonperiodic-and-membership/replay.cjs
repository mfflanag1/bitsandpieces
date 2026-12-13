'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((s,v)=>s+v,0);
const P=k=>Number(k>0&&(k&(k-1))===0),N=k=>1-P(k);
function graph(){const A=[],X=[];return {A,X,add(x){A.push([]);X.push(x);return A.length-1;},
 edge(i,j){assert(i!==j&&!A[i].includes(j));A[i].push(j);A[j].push(i);}};}
const bad=(g,T)=>g.X.reduce((n,x,i)=>n+Number(x!==T(sum(g.A[i].map(j=>g.X[j])))),0);
function maker(T){
 const G=graph(),anti=T(0)===1,b=1,L=5,Q=32,zBits=[],allData=[];
 assert.equal(T(b),Number(!anti));assert.equal(T(L),Number(anti));assert.equal(T(L+b),Number(anti));
 function data(x){
  const M=G.add(anti?1-x:x);let used=0;
  const copy=()=>{assert(used<Q);used++;const v=G.add(x);G.edge(M,v);return v;};
  const D={copy,pad(){while(used<Q)copy();},get used(){return used;}};
  allData.push(D);return D;
 }
 function center(inputs,polarity=anti){
  const s=G.add(0),t=G.add(Number(polarity));G.edge(s,t);for(const v of inputs)G.edge(s,v);
  for(let i=0;i<L;i++)G.edge(t,G.add(0));return s;
 }
 const one=()=>G.add(1);
 function implication(x,y){center(seq(b).map(x.copy).concat(seq(L).map(y.copy)));}
 function z(){const D=data(1);zBits.push(D);return D;}
 function padAll(){
  if(!anti)for(let i=1;i<zBits.length;i++){implication(zBits[i-1],zBits[i]);implication(zBits[i],zBits[i-1]);}
  for(const D of allData)D.pad();
 }
 return {G,anti,b,L,Q,data,center,one,implication,z,padAll};
}
function split(F,A){
 const f=[],x=[],by=A.map(()=>[]);
 for(const c of F)f.push(c.map(j=>{let i=x.length;x.push(A[j]);by[j].push(i);return i;}));
 for(let i=0;i<by.length;i++)for(let j=1;j<by[i].length;j++){
  let a=x.length,b=a+1;x.push(1-A[i],0);f.push([by[i][j-1],a,b],[by[i][j],a,b]);
 }
 const counts=x.map((_,i)=>f.reduce((n,c)=>n+c.filter(j=>j===i).length,0));
 assert(Math.max(...counts)<=3);assert(f.every(c=>sum(c.map(j=>x[j]))===1));
 return {f,x};
}
const F=seq(8).map(()=>[0,1,2]), A=[1,0,0], bounded=split(F,A);
function hardWitness(T){
 const M=maker(T), {G,anti,b,L,data,center,one,implication,z,padAll}=M;
 const D=bounded.x.map(data);
 if(!anti)for(const x of D)implication(x,z());
 for(const c of bounded.f)for(const j of [0,2,3]){
  let q=anti?b:0;while(T(q+1)!==0||T(q+j)!==1)q++;
  const C=q-(anti?b:0),inputs=c.map(i=>D[i].copy());
  if(anti)inputs.push(...seq(C).map(one));
  else{const a=z();inputs.push(...seq(C).map(a.copy));}
  center(inputs);
 }
 padAll();assert.equal(bad(G,T),0);
 return {vertices:G.A.length,maxDegree:Math.max(...G.A.map(a=>a.length)),clauses:bounded.f.length};
}
const W=[hardWitness(P),hardWitness(N)];
function zeroNegative(k){
 const {G,center,z,padAll}=maker(P),x=G.add(0),sensor=G.add(0),q=z();
 G.edge(x,sensor);center([sensor,...seq(7).map(q.copy)]);
 for(let i=0;i<k;i++)G.edge(x,z().copy());
 padAll();assert.equal(bad(G,P),P(k));assert(G.X.some(Boolean));
}
function oneNegative(k){
 const {G,center,one}=maker(N);center(seq(k-1).map(one));
 assert.equal(bad(G,N),N(k));
}
function onePositive(k){
 const {G,center,one}=maker(N),B=seq(3).map(()=>G.add(1));
 for(const x of B){
  const sensor=G.add(0);G.edge(x,sensor);
  center([sensor,one(),one(),one()]);
 }
 for(let i=0;i<k;i++){const r=G.add(1);for(const x of B)G.edge(r,x);}
 assert.equal(bad(G,N),N(k)?0:B.length);
}
let bipProfiles=0;
for(let k=0;k<=12;k++){
 const n=k+1;let exists=false;
 for(let j=1;j<(1<<n);j++){
  let x=seq(k).map(i=>(j>>i)&1),b=(j>>k)&1;
  if(x.every(v=>v===P(b))&&b===P(sum(x)))exists=true;
  bipProfiles++;
 }
 assert.equal(exists,Boolean(P(k)));
 zeroNegative(k);if(k>0)oneNegative(k);onePositive(k);
}
console.log({aperiodicWitnesses:W,unaryQueryCases:51,bipartiteExactProfiles:bipProfiles});

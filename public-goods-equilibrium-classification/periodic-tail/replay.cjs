'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i), sum=a=>a.reduce((s,x)=>s+x,0), periodically=w=>k=>Number(w[k%w.length]);
function graph(){
 const A=[],X=[];return {A,X,add(v){A.push([]);X.push(v);return A.length-1;},
 edge(i,j){assert(i!==j&&!A[i].includes(j));A[i].push(j);A[j].push(i);}};
}
const valid=(G,T,X=G.X)=>X.every((s,i)=>s===T(sum(G.A[i].map(j=>X[j]))));
function neutral(G,T,b,L,mode,inputs,p){
 const anti=mode!=='zero',offset=mode==='single'?1:anti?b:0;
 const S=seq(b).map(()=>G.add(0)),Q=seq(b).map(()=>G.add(Number(anti)));
 for(const s of S){for(const t of Q)G.edge(s,t);for(const x of inputs)G.edge(s,x);}
 if(mode==='single'){
  assert.equal(b,1);const n=G.add(0);G.edge(n,S[0]);G.edge(n,Q[0]);
  for(let i=1;i<p;i++)G.edge(Q[0],G.add(0));
 }else for(let i=0;i<L;i++){const u=G.add(0);for(const t of Q)G.edge(u,t);}
 assert.equal(T(offset+sum(inputs.map(i=>G.X[i]))),0);
}
const F=[[0,1,2],[1,2,3],[0,3,4]], X=[0,1,0,0,1];
assert(F.every(c=>sum(c.map(j=>X[j]))===1));
function build(T,p,B,b,L,mode){
 const G=graph(),anti=mode!=='zero',offset=mode==='single'?1:anti?b:0;
 function data(bit){
  const Main=seq(b).map(()=>G.add(anti?1-bit:bit));
  let q=0;const read=()=>{const r=G.add(bit);for(const v of Main)G.edge(r,v);q++;return r;};
  return {read, pad(){while(q<B||q%p!==b%p)read();assert.equal(T(q),Number(!anti));}};
 }
 const bits=X.map(data),z=anti?null:data(1), Z=()=>anti?G.add(1):z.read();
 if(!anti)for(const x of bits)neutral(G,T,b,L,mode,seq(b).map(x.read).concat(seq(L).map(Z)),p);
 for(const clause of F)for(const j of [0,2,3]){
  let c=B;
  while(c<B+p&&(T(offset+c+1)!==0||T(offset+c+j)!==1))c++;
  assert(c<B+p);
  const inputs=clause.map(i=>bits[i].read()).concat(seq(c).map(Z));
  neutral(G,T,b,L,mode,inputs,p);
 }
 for(const x of bits.concat(z?[z]:[]))x.pad();
 assert(valid(G,T));if(!anti)assert(valid(G,T,G.X.map(()=>0)));
 return G;
}
const zero5=periodically('00101'),one5=periodically('10101'),single7=periodically('1000000');
const mis0=k=>k===0?0:periodically('101')(k),mis1=k=>k===0?1:periodically('011')(k);
const lifted=['pure leading-zero nonsubgroup','pure leading-one nonsubgroup','pure singleton-one','transient mismatch T0=0','transient mismatch T0=1'];
const gs=[build(zero5,5,0,2,1,'zero'),build(one5,5,0,1,4,'one'),build(single7,7,0,1,0,'single'),
 build(mis0,3,1,3,1,'zero'),build(mis1,3,1,3,1,'one')];
const m=p=>k=>Number(k%p!==0), p=5,T=m(p),S=k=>T(k+1);
const h=build(S,p,0,p-1,1,'one');
while(h.X.length%p===0)h.add(1);
const original=h.X.length, D=seq(original).map(i=>{let r=h.add(1),d=h.add(1);h.edge(i,r);h.edge(r,d);return d;});
for(let i=0;i<original;i++)for(let j=i+1;j<original;j++)h.edge(D[i],D[j]);
assert(valid(h,T));assert(valid(h,T,h.X.map(()=>0)));
function clone(g,a){
 const q=graph(),V=g.X.map(s=>seq(a).map(()=>q.add(s)));
 for(let i=0;i<g.A.length;i++)for(const j of g.A[i])if(i<j)for(const v of V[i])for(const w of V[j])q.edge(v,w);return q;
}
const matched=k=>k===0?0:k<6?1-zero5(k):zero5(k);
const matchedWitness=clone(gs[0],6);assert(valid(matchedWitness,matched));
let singletonTruthRows=0;
for(let p=3;p<=15;p++)for(let s=0;s<2;s++)for(let t=0;t<2;t++){
 const n=Number(s===0&&t===0),k=s+n+(p-1)*(1-t);
 assert.equal(t===Number(k%p===0),s===0&&t===1);singletonTruthRows++;
}
const noF=seq(4).map(i=>seq(4).filter(j=>i!==j));
for(let m=0;m<16;m++)assert(!noF.every(c=>sum(c.map(i=>(m>>i)&1))===1));
console.log({witnessOrders:Object.fromEntries(lifted.map((s,i)=>[s,gs[i].X.length])),
 singletonZero:h.X.length, transientMatched:matchedWitness.X.length,singletonTruthRows,negativeSourceAssignments:16});

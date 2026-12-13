'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((s,v)=>s+v,0);
const odd=k=>k%2,even=k=>1-k%2, flip=(f,...I)=>k=>I.includes(k)?1-f(k):f(k);
function graph(){const A=[],X=[];return {A,X,add(x){A.push([]);X.push(x);return A.length-1;},
 edge(i,j){assert(i!==j&&!A[i].includes(j));A[i].push(j);A[j].push(i);}};}
const valid=(g,T,x=g.X)=>x.every((v,i)=>v===T(sum(g.A[i].map(j=>x[j]))));
const F=[[0,1,2],[1,2,3],[0,3,4]],yes=[0,1,0,0,1];assert(F.every(f=>sum(f.map(j=>yes[j]))===1));
function modular(T,tau,B,b,L,d,mode){
 const G=graph(), anti=T(0)===1, bias=anti?(mode==='exception'?1:b):0;
 assert(T(d)!==tau(d));assert(d>=bias);assert(T(0)===Number(anti));
 assert(T(mode==='exception'?1:b)===Number(!anti));
 const spike=T(d)===1,W=2*B+1;let h=B+bias;
 while(tau(h)!==1)h++;
 const witness=spike?yes.map(x=>1-x):yes;
 const mainSize=mode==='exception'?1:b;
 function bit(x){const M=seq(mainSize).map(()=>G.add(anti?1-x:x));let Q=0;
  const read=()=>{Q++;const r=G.add(x);for(const a of M)G.edge(a,r);return r;};
  return {read,pad(){while(Q<B||T(Q)!==Number(!anti))read();}};
 }
 const x=witness.map(bit), z=anti?null:bit(1), cst=()=>anti?G.add(1):z.read();
 function C(inputs){
  const s=seq(b).map(()=>G.add(0)),t=seq(mode==='exception'?1:b).map(()=>G.add(Number(anti)));
  for(const a of s){for(const j of t)G.edge(a,j);for(const j of inputs)G.edge(a,j);}
  for(let i=0;i<L;i++){const u=G.add(0);for(const j of t)G.edge(u,j);}
  assert.equal(T(bias+sum(inputs.map(i=>G.X[i]))),0);
 }
 if(!anti)for(const v of x)C(seq(b).map(v.read).concat(seq(L).map(cst)));
 function test(f,shift){C(f.flatMap(i=>seq(W).map(x[i].read)).concat(seq(shift-bias).map(cst)));}
 for(const f of F)if(spike)test(f,d);else{
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)test([f[i],f[j]],d);
  test(f,h);
 }
 for(const v of x.concat(z?[z]:[]))v.pad();
 assert(valid(G,T));if(!anti)assert(valid(G,T,G.X.map(()=>0)));
 // Exact constraint table, independent of any heuristic Boolean encoder.
 for(let k=0;k<=(spike?3:2);k++)assert.equal(T(d+W*k),Number(spike?k!==2:k===2));
 for(let k=0;k<=3;k++)assert.equal(T(h+W*k),1-k%2);
 return G.A.length;
}
const tests=[
 ['zero/aligned hole',flip(odd,1),odd,2,3,1,1,'zero'],
 ['zero/aligned spike',flip(odd,2),odd,3,2,4,2,'zero'],
 ['zero/mismatch hole',flip(even,0),even,1,2,1,0,'zero'],
 ['zero/mismatch spike',flip(even,0,1),even,2,2,3,1,'zero'],
 ['one/aligned hole',flip(even,2),even,3,2,4,2,'one'],
 ['one/aligned spike',flip(even,3),even,4,1,3,3,'one'],
 ['one/mismatch even spike',flip(odd,0,4),odd,5,2,5,4,'one'],
 ['one/mismatch odd hole',flip(odd,0,2,3),odd,4,3,2,3,'one'],
 ['one/exception E',flip(odd,0,1),odd,2,2,3,1,'exception'],
];
const results={};for(const [name,...params] of tests)results[name]=modular(...params);

const B2=k=>Number(k===0||k%2===1);
const r4=k=>Number(k<4||(k-4)%2===1);
let ors=0,exceptionRows=0;
for(let k=0;k<=3;k++){
 let n=0;for(let s=0;s<2;s++)for(let t=0;t<2;t++)for(let u=0;u<2;u++)
 if(t===B2(2+s+u)&&u===B2(2+t)&&s===B2(t+k)){assert.equal(s,0);n++;}
 assert.equal(n,Number(k>0));ors++;
}
const E=flip(odd,0,1);
for(let s=0;s<2;s++)for(let t=0;t<2;t++){
 assert.equal(t===E(2*s+3*(1-t)),s===0&&t===1);exceptionRows++;
}
function plateau(){
 const G=graph(),V=[],assignment=[1,0,1];
 function leaf(v){G.edge(v,G.add(1));}
 for(const x of assignment){const a=G.add(x),b=G.add(1-x);V.push([a,b]);G.edge(a,b);leaf(a);leaf(b);}
 const C=[[[0,0],[1,0],[2,1]],[[0,1],[1,1]],[[2,0]]];
 for(const c of C){const a=c.map(([i,j])=>V[i][j]),k=sum(a.map(i=>G.X[i]));assert(k>0);
  const s=G.add(0),t=G.add(k%2),u=G.add(k%2);G.edge(s,t);G.edge(t,u);
  for(const z of [t,t,u,u])leaf(z);for(const z of a)G.edge(s,z);
 }
 assert(valid(G,B2));const n=G.A.length;
 for(const i of seq(n)){leaf(i);leaf(i);}
 assert(valid(G,r4));return [n,G.A.length];
}
const noF=seq(4).map(i=>seq(4).filter(j=>j!==i));
for(let m=0;m<16;m++)assert(!noF.every(c=>sum(c.map(i=>(m>>i)&1))===1));
console.log({modularWitnessOrders:results,plateauBaseAndLift:plateau(),ors,exceptionRows,negativeTruthAssignments:16});

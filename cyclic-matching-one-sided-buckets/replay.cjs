'use strict';
const assert=require('node:assert/strict');
const seq=n=>Array.from({length:n},(_,i)=>i);
const ordered=(first,n)=>[first,...seq(n).filter(i=>i!==first)];
function run(P){
 const d=P.length,n=P[0].length, active=P.map(()=>Array(n).fill(true)), done=[],sizes=[];
 while(done.length<n){
  let curr=[0,active[0].indexOf(true)], trace=[], idx=new Map;
  while(!idx.has(curr.join(','))){
   let [s,i]=curr,j=(s+1)%d; idx.set(curr.join(','),trace.length); trace.push(curr);
   curr=[j,P[s][i].find(x=>active[j][x])];
  }
  let cyc=trace.slice(idx.get(curr.join(','))),z=cyc.findIndex(c=>c[0]===1);
  cyc=cyc.slice(z).concat(cyc.slice(0,z)); assert.equal(cyc.length%d,0);sizes.push(cyc.length);
  for(let i=0;i<cyc.length;i+=d){const T=Array(d);for(const [s,j] of cyc.slice(i,i+d)){T[s]=j;active[s][j]=false;}done.push(T);}
 }
 return {done,sizes};
}
function blockers(P,M){
 let d=P.length,n=P[0].length,D=P.map(()=>Array(n)),R=P.map(s=>s.map(a=>a.map((_,i)=>a.indexOf(i))));
 for(const T of M)for(let s=0;s<d;s++){assert.equal(D[s][T[s]],undefined);D[s][T[s]]=T[(s+1)%d];}
 const out=[];
 for(let j=0;j<n**d;j++){
  let v=j,T=[];for(let s=0;s<d;s++){T.push(v%n);v=Math.floor(v/n);}
  if(T.every((a,s)=>R[s][a][T[(s+1)%d]]<R[s][a][D[s][a]]))out.push(T);
 }
 return out;
}
const p9=[seq(3).map(i=>ordered((i+1)%3,3)), ...seq(2).map(()=>seq(3).map(i=>ordered(i,3)))];
const c9=run(p9);assert.deepEqual(c9.sizes,[9]);assert.deepEqual(blockers(p9,c9.done),[]);
const p16=[seq(4).map(i=>ordered((i+1)%4,4)), ...seq(3).map(()=>seq(4).map(i=>ordered(i,4)))];
const c16=run(p16);assert.deepEqual(c16.sizes,[16]);assert.deepEqual(blockers(p16,c16.done),[]);
const f=seq(3).map(s=>seq(4).map(i=>i>=2?[0,2,3,1]:(s===0?[1-i,2,3,i]:[i,2,3,1-i])));
const inside=[[0,0],[1,1],[2,1],[0,1],[1,0],[2,0]];
let fail=0;
for(let t=0;t<3;t++){
 let cyc=inside.slice(t).concat(inside.slice(0,t)),base=[];
 for(let i=0;i<6;i+=3){const T=[];for(const [s,j] of cyc.slice(i,i+3))T[s]=j;base.push(T);}
 for(let b=0;b<2;b++)for(let c=0;c<2;c++){
   const M=base.concat([[2,2+b,2+c],[3,3-b,3-c]]);
   assert(blockers(f,M).length>0);fail++;
 }
}
assert.equal(fail,12);
const perms=a=>a.length===0?[[]]:a.flatMap((i,j)=>perms(a.filter((_,k)=>j!==k)).map(r=>[i,...r]));
let stable=null;
for(const B of perms(seq(4)))for(const C of perms(seq(4))){const M=seq(4).map(i=>[i,B[i],C[i]]);if(!stable&&blockers(f,M).length===0)stable=M;}
assert(stable);
let seed=8373; const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);};
const shuffle=a=>{a=a.slice();for(let i=a.length-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;};
let fixtures=0;
for(const [d,n] of [[3,6],[4,7]])for(let r=0;r<32;r++){
 const P=seq(d).map((s)=>seq(n).map(()=>s!==0?shuffle(seq(n)):seq(Math.ceil(n/d)).flatMap(j=>shuffle(seq(n).slice(j*d,(j+1)*d)))));
 const g=run(P);assert.deepEqual(blockers(P,g.done),[]);fixtures++;
}
console.log({nineCycle:c9.sizes,fourSideCycle:c16.sizes,greedyFailures:fail,stableWidthFourWitness:stable,fixtures});

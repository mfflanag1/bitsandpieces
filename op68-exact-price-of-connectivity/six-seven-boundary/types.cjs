'use strict';
const assert=require('node:assert/strict');
const key=a=>a.slice().sort().join('+');
function types(n){
 const c=[];for(let i=1;i<=n;i++){c.push(['P'+i,i]);if(i>=3&&i!==4)c.push(['C'+i,i]);}
 const out=[];
 function visit(rem,min,a){
  if(!rem){out.push(key(a));return;}
  for(let j=min;j<c.length;j++)if(c[j][1]<=rem)visit(rem-c[j][1],j,[...a,c[j][0]]);
 }
 visit(n,0,[]);return out;
}
function missing(name){
 let e=[],l=0;
 for(const comp of name.split('+')){
  const p=+comp.slice(1);
  for(let i=1;i<p;i++)e.push([l+i-1,l+i]);
  if(comp[0]==='C')e.push([l,l+p-1]);
  l+=p;
 }
 return e;
}
function gInfo(n,e){
 const F=(1<<n)-1, vs=Array.from({length:n},(_,i)=>i);
 const bits=Array.from({length:F+1},(_,s)=>vs.filter(i=>s&(1<<i)));
 const a=vs.map(i=>F^(1<<i));for(const [i,j] of e){a[i]^=1<<j;a[j]^=1<<i;}
 const connected=new Uint8Array(F+1);
 for(let s=1;s<=F;s++){
  let seen=s&-s, prev;
  do{prev=seen;for(const i of bits[prev])seen|=a[i]&s;}while(prev!==seen);
  connected[s]=seen===s;
 }
 const cuts=bits.map((_,s)=>s).filter(s=>connected[s]&&connected[F^s]);
 function linked(k){
  for(let x=1;x<F;x++)if(bits[x].length===2)
   for(let y=1;y<F;y++)if((x&y)===0&&bits[y].length===k&&
    !cuts.some(s=>(s&x)===x&&(s&y)===0))return [false,[x,y]];
  return [true,null];
 }
 return {bits,cuts,linked};
}
function compKey(n,e){
 const a=Array.from({length:n},()=>[]);for(const [i,j] of e){a[i].push(j);a[j].push(i);}
 if(a.some(u=>u.length>2))return null;
 const visited=new Set(), parts=[];
 for(let i=0;i<n;i++)if(!visited.has(i)){
  const w=new Set([i]);for(const j of w)for(const k of a[j])w.add(k);
  for(const j of w)visited.add(j);
  const c=[...w].every(j=>a[j].length===2);
  if(c&&w.size===4)return null;
  parts.push((c?'C':'P')+w.size);
 }
 return key(parts);
}
function classif(n){
 const m=new Map();
 for(const name of types(n)){
  const e=missing(name); assert.equal(compKey(n,e),name);
  const {linked}=gInfo(n,e);
  const [a]=linked(n-3),[b]=linked(n-4),[c]=linked(n-5);
  const rank=e.length===0?0:a?1:b?2:c?3:4;
  m.set(name,{rank,e,firstBadK:rank>1?n-rank-1:null});
 }
 // The largest graphs in each complement closure suffice by monotonicity.
 for(const [name,o] of m){
  o.maximal=true;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!o.e.some(([x,y])=>i===x&&j===y)){
    const k=compKey(n,[...o.e,[i,j]]);if(k!==null&&m.get(k).rank===o.rank)o.maximal=false;
  }
 }
 return m;
}
if(require.main===module)for(const n of [6,7]){
 const m=classif(n);
 console.log(n,m.size, [...m].map(([name,o])=>[name,o.rank,o.maximal]));
}
module.exports={types,missing,gInfo,compKey,classif};

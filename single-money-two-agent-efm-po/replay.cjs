'use strict';
const assert=require('node:assert/strict');
// Integer values via deterministic PRNG; stocks and shares scaled by 4.
let state=0x4b1d4a89;
const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0; return Math.floor(state/4294967296*n);};
let profiles=0, checked=0, below=0, zeros=0, positiveDeletion=0;
function test(v,w){
 const m=v.length,T=v.reduce((a,b)=>a+b,0),U=w.reduce((a,b)=>a+b,0), P=[];
 for(let z=0;z<2**m;z++){
  let a=0,b=0,opp1=[],opp2=[];
  for(let i=0;i<m;i++)if(z&(1<<i)){a+=v[i];opp2.push(w[i]);}else{b+=w[i];opp1.push(v[i]);}
  P.push({a,b,d1:T-2*a,d2:U-2*b,opp1,opp2});
 }
 const ss=P.filter(p=>p.d1+p.d2<=0);
 const D=Math.min(...ss.map(p=>Math.max(0,p.d1,p.d2)));
 const L=ss.filter(p=>p.d1===D&&p.d2<=-D).sort((p,q)=>q.b-p.b)[0];
 const R=ss.filter(p=>p.d2===D&&p.d1<=-D).sort((p,q)=>q.a-p.a)[0];
 const fair=(p,M,x)=>{
  const e1=(4*p.a+x)-(4*(T-p.a+M)-x);
  const e2=(4*(p.b+M)-x)-(4*(U-p.b)+x);
  return (4*M-x>0?e1>=0:e1+4*Math.max(0,...p.opp1)>=0)
      && (x>0?e2>=0:e2+4*Math.max(0,...p.opp2)>=0);
 };
 const optimal=(p,M,x)=>!P.some(q=>q.a+q.b>p.a+p.b&&
     Math.max(0,x+4*(p.a-q.a))<=Math.min(4*M,x+4*(q.b-p.b)));
 profiles++;
 for(const M of new Set([0,1,Math.max(0,D-1),D,D+1,Math.max(T,U)+1])){
  let witness=null, efExists=false;
  for(const q of P){
   const lo=Math.max(0,2*(M+q.d1)),hi=Math.min(4*M,2*(M-q.d2));
   if(lo<=hi){efExists=true;if(!witness||q.a+q.b>witness[0].a+witness[0].b)witness=[q,lo];}
  }
  assert.equal(efExists,M>=D);
  if(M<D){
   below++; const p=L??R,x=L?4*M:0;assert(p);witness=[p,x];
   const items=L?p.opp1:p.opp2;
   assert(items.some(t=>t>0));
   for(const g of items)if(g>0){assert(g>=D);positiveDeletion++;}
  }
  assert(fair(witness[0],M,witness[1]));
  assert(optimal(witness[0],M,witness[1]));
  if(M===0)zeros++;
  checked++;
 }
}
for(let n=0;n<=7;n++)for(let i=0;i<160;i++)test(Array.from({length:n},()=>rnd(13)),Array.from({length:n},()=>rnd(13)));
test([4,3],[5,4]);
test([1,2,2],[1,4,4]);
test([1,2,0],[1,2,1]);
console.log({profiles,stockChecks:checked,belowThreshold:below,zeroStock:zeros,positiveDeletion});


"use strict";
let state = 102197;
function rnd(n) { state = (Math.imul(state, 1664525) + 1013904223) >>> 0; return (state >>> 8) % n; }
const pop = x => { let k=0; while(x){x&=x-1;k++;} return k; };
const ok=(condition, label) => { if (!condition) throw Error(label); };
let options=0, profiles=0, partitions=0, degenerate=0, exact=0, sharp=0, sharpComparisons=0;
for (let m=0;m<=7;m++) for(let n=2;n<=4;n++) for(let trial=0;trial<32;trial++){
  const u=(1<<m)-1,r=n-1;
  const clauses=Array.from({length:2+rnd(5)},()=>Array.from({length:m},()=>rnd(11)));
  const v=Array.from({length:u+1},(_,s)=>Math.max(...clauses.map(c=>c.reduce((a,b,j)=>a+((s&(1<<j))?b:0),0))));
  let mxs=Infinity;
  const b=Array(n).fill(0);
  function enumerate(i){
    if(i<m){for(let j=0;j<n;j++){b[j]^=1<<i;enumerate(i+1);b[j]^=1<<i;}return;}
    const x=b[0], vx=v[x];
    for(let j=1;j<n;j++) for(let s=b[j];s;s=(s-1)&b[j]){
      if(v[x|s]>vx && v[b[j]^s]>vx) return;
    }
    mxs=Math.min(mxs,vx);partitions++;
  }
  enumerate(0);profiles++;
  for(let a=0;a<=u;a++) if(v[a]>=mxs){
    const exactSize=Array(m+1).fill(0);
    for(let s=u^a;;s=(s-1)&(u^a)){
      const k=pop(s);exactSize[k]=Math.max(exactSize[k],v[a|s]);
      if(!s)break;
    }
    let best=v[a];
    for(let h=1;h<=m+2;h++){
      best=Math.max(best,exactSize[h]||0);
      ok(h*v[u]<=(2*r*h+r)*best,"exact XOS bound");
      if(best===0)degenerate++;
      if(best>0 && h*v[u]===(2*r*h+r)*best)exact++;
      options++;
    }
  }
}
for(let n=2;n<=30;n++) for(let h=1;h<=30;h++){
  const r=n-1,k=2*h+1;
  const value=(x,ordinary)=>Math.max(x?h:0,ordinary); // multiply every value by h
  for(let s=1;s<=k;s++) if(value(true,s)>value(true,0)){
    ok(value(false,k-s)<=value(true,0),"sharp certificate EFX");sharpComparisons++;
  }
  let best=0;
  for(let j=0;j<=h;j++) best=Math.max(best,value(true,j));
  ok(best>0 && h*value(true,k*r)===(2*r*h+r)*best,"sharp family ratio");
  sharp++;
}
console.log(JSON.stringify({profiles,partitions,options,degenerate,exact,sharp,sharpComparisons}));


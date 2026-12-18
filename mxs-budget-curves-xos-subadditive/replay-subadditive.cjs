const assert=require('node:assert/strict');
const cnt=s=>{let n=0; for(;s;s&=s-1)n++; return n;};
let seed=20441083;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>8;};
function ef(v,x,y){
 if(v[y]<=v[x])return true;
 for(let s=y;s;s=(s-1)&y)if(v[s|x]>v[x]&&v[y^s]>v[x])return false;
 return true;
}
function best(v,a,M,h=1){
 let b=v[a], y=M^a;
 for(let s=y;s;s=(s-1)&y)if(cnt(s)<=h)b=Math.max(b,v[a|s]);return b;
}
let valuationChecks=0, bounds=0, witness=0;
function valid(v,M){
 for(let x=0;x<=M;++x)for(let y=0;y<=M;++y){
 assert(v[x|y]<=v[x]+v[y]); if((x&y)===x)assert(v[x]<=v[y]);++valuationChecks;
 }
}
for(let t=0;t<480;++t){
 const M=(1<<(3+t%4))-1;const n=2+t%2;
 // Independent oracle: all weighted bundle patterns; minimum set-cover cost for each target.
 const price=Array.from({length:M+1},(_,i)=>i?1+rand()%25:0);
 const v=[0];
 for(let s=1;s<=M;s++){
  v[s]=Infinity;
  for(let z=1;z<=M;z++)if(z&s)v[s]=Math.min(v[s],price[z]+v[s&~z]);
 }
 valid(v,M);
 const B=[1,2,3,4].map(h=>Array.from({length:M+1},(_,a)=>best(v,a,M,h)));
 function scan(x,remaining,slots){
  if(slots===0){
   if(remaining)return;
   for(let a=0;a<=M;++a)if(v[a]>=v[x]){for(let i=0;i<B.length;++i){assert(v[M]<=(2*(n-1)+Math.ceil((n-1)/(i+1)))*B[i][a]);++bounds;}} return;
  }
  for(let y=remaining;;y=(y-1)&remaining){if(ef(v,x,y))scan(x,remaining^y,slots-1);if(!y)break;}
 }
 for(let x=0;x<=M;++x) scan(x,M^x,n-1);
}
for(let h=1;h<=12;h++)for(let n=2;n<=100;n++){
 const r=n-1,L=2*h+1;
 const vv=(k,x)=>k?Math.ceil(k/h):+x;
 assert.equal(vv(h,1),1);
 assert.equal(vv(L*r,1),2*r+Math.ceil(r/h));
 if(h===1)assert.equal(vv(L*r,1),3*r);
 for(let k=1;k<=L;k++)if(vv(k,1)>vv(0,1))assert(vv(L-k,0)<=1);
 for(let a=0;a<=L;a++)for(let b=0;b<=L;b++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++){
 assert(vv(a+b,x|y)<=vv(a,x)+vv(b,y));
 }
 ++witness;
}
console.log({valuationChecks,bounds,witness});


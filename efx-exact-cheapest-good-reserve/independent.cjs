"use strict";
const assert=require("node:assert/strict");
const cmp=(a,b)=>a<b?-1:a>b?1:0;
const ceil=(a,d)=>a<0n?a/d:(a+d-1n)/d;
const sum=x=>x.reduce((a,b)=>a+b,0n);
const max=(a,b)=>a>b?a:b;
function pcmp(b,x,i,y,j){
 const [a,d]=b[i],[c,e]=b[j];
 return cmp((a+x*d)*e,(c+y*e)*d)||i-j;
}
function compressed(b,R){
 const mass=s=>b.map(([a,d])=>max(0n,ceil(s*d-a,d)));
 let lo=0n,hi=b.reduce((h,[a,d])=>max(h,ceil(a,d)),0n)+R+1n;
 while(hi-lo>1n){const m=(lo+hi)/2n;if(sum(mass(m))<=R)lo=m;else hi=m;}
 const x=mass(lo),next=x.map((_,i)=>i).sort((i,j)=>pcmp(b,x[i],i,x[j],j));
 const left=R-sum(x);assert(0n<=left&&left<BigInt(b.length));
 for(let t=0;t<Number(left);t++)x[next[t]]++;
 return x;
}
function serial(b,R){
 const x=b.map(()=>0n);
 for(let t=0n;t<R;t++){
  let j=0;for(let i=1;i<b.length;i++)if(pcmp(b,x[i],i,x[j],j)<0)j=i;
  x[j]++;
 }
 return x;
}
function rankCut(b,x,R){
 assert.equal(sum(x),R);
 for(let i=0;i<b.length;i++)if(x[i]>0n)for(let j=0;j<b.length;j++)assert(pcmp(b,x[i]-1n,i,x[j],j)<0);
}
const controls=[[[0n,1n]],[[3n,2n],[0n,1n],[3n,2n]],[[0n,1n],[3n,1n],[3n,1n]],[[1n,3n],[2n,6n],[99n,2n]],[[200n,3n],[2n,9n],[0n,1n],[14n,7n]],[[10n**70n,3n],[10n**69n,1n],[10n**68n,5n]]];
let seed=270612, small=0,large=0,steps=0;
function rand(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k;}
function test(b,R){const x=compressed(b,R);rankCut(b,x,R);assert.deepEqual(x,serial(b,R));small++;steps+=Number(R);}
for(const b of controls){
 for(const R of [0n,1n,2n,3n,13n,127n,256n])test(b,R);
 for(const R of [10n**30n,10n**80n+123456789n]){rankCut(b,compressed(b,R),R);large++;}
}
for(let t=0;t<512;t++){
 const b=Array.from({length:1+rand(6)},()=>[BigInt(rand(1000)),1n+BigInt(rand(79))]);
 test(b,BigInt(rand(257)));
 if(t%4===0){const R=10n**50n+BigInt(rand(1000000));rankCut(b,compressed(b,R),R);large++;}
}
// EFX with only coins: feasible totals are upward-closed, feasible vectors are not.
const pure=x=>x.every((a,i)=>x.every((b,j)=>i===j||b===0||a>=b-1));
assert(pure([1,0])&&!pure([2,0])&&pure([1,1]));
console.log(JSON.stringify({small,large,serialSteps:steps,vectorClosureNegativeControl:"(1,0) EFX, (2,0) not EFX"}));

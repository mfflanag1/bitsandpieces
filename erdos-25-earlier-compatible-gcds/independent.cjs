"use strict";
let seed=0x12670825, tests=0,cuts=0,anchors=0,quot=0,eq=0;
function R(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const active=(n,q,b)=>n>=q&&(n-b)%q===0;
const mod=(n,q)=>((n%q)+q)%q;
function K(g){return g.map(([q,a],i)=>new Set(g.flatMap(([r,b],j)=>{let d=gcd(q,r);return j<i&&d>1&&mod(a-b,d)===0?[d]:[]})).size);}
for(let it=0;it<3000;it++){
 const g=[], seen=new Set;let len=R(8)+1;
 for(let i=0;i<len;i++){let q=1+R(12),a=R(q);if(seen.has(q+":"+a))continue;seen.add(q+":"+a);g.push([q,a]);}
 const period=g.reduce((L,[q])=>L*q/gcd(L,q),1);let H=0;
 for(let n=0;n<period;n++)if(g.some(([q,a])=>n%q===a))H++;
 const row=K(g), k=Math.max(...row);tests++;
 for(let s=0;s<4;s++){
  const X=1+R(31), weights=g.map(()=>0);
  for(let n=1;n<=X;n++){let j=g.findIndex(([q,a])=>active(n,q,a));if(j>=0)weights[j]++;}
  let T=weights.reduce((a,b)=>a+b,0), second=0;
  for(const [i,[q,a]] of g.entries())for(const [j,[r,b]] of g.entries()){let d=gcd(q,r);if(mod(a-b,d)===0)second+=weights[i]*weights[j]*d;}
  if(T*T*period>H*second||second>T*T+X*T*(2*k+1))throw Error("moment");
  if(H<period&&T*(period-H)>X*(2*k+1)*H)throw Error("fractional bound");
  if(T*period>X*(2*k+2)*H)throw Error("linear bound");
  cuts++;
 }
 for(const [i,[q,a]] of g.entries()){
  const parts=new Map;
  for(const [j,[r,b]] of g.entries()){
   let d=gcd(q,r);if(j<=i||d===1||mod(a-b,d))continue;
   let c=a%d;if(!parts.has(d))parts.set(d,[]);
   let m=r/d,h=(b-c)/d;parts.get(d).push([m,h,j]);
   for(let t=-2;t<=2*q*r;t++){if(active(c+d*t,r,b)!==active(t,m,h))throw Error("activation");eq++;}
  }
  for(const L of parts.values()){const w=K(L);for(const [v,item] of L.entries()){if(w[v]>row[item[2]]-1)throw Error("induction");quot++;}anchors++;}
 }
}
const bigGcd=(a,b)=>b?bigGcd(b,a%b):a;
const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n];
const modulus=primes.slice(0,12).reduce((a,b)=>a*b,1n);
const star=[modulus,...primes.slice(0,12).map((p,j)=>p*primes[j+12])];
const vals=(i,test)=>new Set(star.flatMap((b,j)=>{const d=bigGcd(star[i],b);return test(j,i)&&d>1n?[d]:[];})).size;
const earlier=star.map((_,i)=>vals(i,(j,k)=>j<k));
const hubLater=vals(0,(j,k)=>j>k);
if(Math.max(...earlier)!==1||hubLater!==12)throw Error("strict fixture");
console.log(JSON.stringify({tests,cuts,anchors,quot,eq,fixtureEarlier:1,fixtureHubLater:hubLater}));

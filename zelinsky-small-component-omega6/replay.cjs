'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a;
const pow=(a,k)=>a**BigInt(k);
function prime(n){if(n<2n)return false;if(n%2n===0n)return n===2n;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n)return false;return true;}
const admiss=(q,r,f,k)=>r*pow(q,k)>2n*f*pow(q-1n,k);
function hi(r,f,k,start){if(!admiss(start,r,f,k))return start-1n;let a=start,b=2n*a;while(admiss(b,r,f,k)){a=b;b*=2n;}while(a+1n<b){let u=(a+b)/2n;if(admiss(u,r,f,k))a=u;else b=u;}return a;}
function* next(q){for(let n=q%2n===0n?q+1n:q;;n+=2n)if(prime(n))yield n;}
function enumerate(k){
 const n=BigInt(k);let prefixes=0,tested=0,skip=0,over=false,maxUp=0n;
 const out=[];
 function go(r,f,ps,T){
  prefixes++;
  const prev=ps.at(-1)??1n,rem=k-ps.length;
  if(ps.length){
  if(gcd(r,f)>T){skip++;return;}
  const g=next(prev+2n);let a=r,b=f;for(let i=0;i<rem;i++){const q=g.next().value;a*=q;b*=q-1n;}if(a<=2n*b)return;
  }
  if(rem===1){
   const d=2n*f-r;if(d<=0n)throw Error('prefix');
   for(let x=1n;x<=T;x+=2n)if(x%gcd(r,f)===0n&& (2n*f-x)%d===0n){const p=(2n*f-x)/d;if(p>prev&&prime(p))out.push([ps.concat(p),x]);}
   return;
  }
  const U=ps.length?hi(r,f,rem,prev+2n):(2n*n+3n)/3n;
  if(U>maxUp)maxUp=U;
  for(let q=prev+2n;q<=U;q+=2n){
   tested++;
   if(!prime(q))continue;
   const rr=r*q,ff=f*(q-1n);
   if(rr>=2n*ff)continue;
   go(rr,ff,ps.concat(q),ps.length?T:(n+q-2n)/2n);
   if(over)break;
  }
 }
 go(1n,1n,[],0n);
 return {k,prefixes,tested,skip,over,maxUp:String(maxUp),out:out.map(([p,x])=>[p.map(String),String(x)])};
}

const assert=require('node:assert/strict');
const result=[enumerate(5),enumerate(6)];
assert.deepEqual(result,[
{k:5,prefixes:117,tested:475,skip:28,over:false,maxUp:"511",out:[]},
{k:6,prefixes:14863,tested:123831,skip:4425,over:false,maxUp:"131071",out:[[["3","5","17","257","117163","148727"],"3"]]}
]);
const [pstr,xstr]=result[1].out[0],p=pstr.map(BigInt),x=BigInt(xstr);
const R=p.reduce((a,b)=>a*b),F=p.reduce((a,b)=>a*(b-1n),1n);
assert.equal(R,1141967133868035n);assert.equal(R-2n*F,x);
function threshold(q){let B=q*q;while(B<2n*R)B*=q;return B;}
const B=p.map(threshold);
assert.equal(B[0],3n**33n);assert.equal(B[2],17n**13n);
assert(B[0]>4n*R&&B[2]>4n*R&&B.every(b=>b>=2n*R));
console.log(JSON.stringify(result));
console.log("The sole remaining support fails the exact 3/4+1/4+4/2 deficiency bound.");

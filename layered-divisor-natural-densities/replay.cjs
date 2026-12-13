'use strict';
const assert=require('node:assert/strict');
const divisors=n=>{const ds=[];for(let d=1;d*d<=n;d++)if(n%d===0){ds.push(d);if(d*d<n)ds.push(n/d);}return ds.sort((a,b)=>a-b);};
const sum=a=>a.reduce((s,x)=>s+x,0);
const prime=n=>n>=2&&divisors(n).length===2;
const nextPrime=x=>{for(let p=x+1;;p++)if(prime(p))return p;};
function dp(n,separated){
  const ds=divisors(n),s=sum(ds);
  if(s%2)return false;
  const goal=s/2-(separated?n:0);
  if(goal<0)return false;
  let bits=1n;
  const mask=(1n<<BigInt(goal+1))-1n;
  for(const d of (separated?ds.slice(1,-1):ds))if(d<=goal)bits=(bits|(bits<<BigInt(d)))&mask;
  return Boolean(bits&(1n<<BigInt(goal)));
}
let cases=0,positives=0;
for(let m=1;m<=100;m++){
 const sm=sum(divisors(m)),p=nextPrime(4*sm),r=nextPrime(p);
 for(const q of (m<=29?[p,p*p,p*r]:[p])){
  const sq=sum(divisors(q));
  assert(sm*(sq-q)<q);
  const loose=dp(m,false);
  assert.equal(dp(m*q,false),loose);
  assert.equal(dp(m*q,true),loose);
  cases++;positives+=Number(loose);
 }
}
assert.equal(cases,158);assert.equal(positives,30);
assert(dp(20,false));assert(!dp(20,true));assert(dp(945,true));
assert.equal(sum(divisors(945)),1920);assert.equal(945+15,960);assert.equal(945%15,0);
const m=120,q=367, D=divisors(m), first=[120],second=[60,40,20],third=D.filter(d=>!first.includes(d)&&!second.includes(d));
assert(prime(q));assert(sum(D)<q);assert.deepEqual([first,second,third].map(sum),[120,120,120]);
const rows=[first,second,third];
const lifted=rows.map((a,i)=>a.concat(rows[(i+2)%3].map(d=>d*q)));
assert.deepEqual(lifted.flat().sort((a,b)=>a-b),divisors(m*q));
assert.deepEqual(lifted.map(sum),Array(3).fill(120*(1+q)));
assert.notEqual(lifted.findIndex(a=>a.includes(1)),lifted.findIndex(a=>a.includes(m*q)));
console.log({separators:cases,positive:positives,negative:cases-positives,qOneLooseNotSeparated:20,oddSeparated:945,threeLayerLift:m*q});

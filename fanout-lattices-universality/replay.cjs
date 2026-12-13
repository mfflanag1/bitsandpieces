"use strict";
const assert=require("node:assert/strict");
const bits=x=>x.toString(2).replace(/0/g,"").length;
const subset=(x,y)=>(x&y)===x;
function checkLattice(F,n,expected) {
  const U=(1<<n)-1, sorted=F.slice().sort((a,b)=>bits(a)-bits(b));
  const cover=(x,y)=>x!==y&&subset(x,y)&&!F.some(z=>z!==x&&z!==y&&subset(x,z)&&subset(z,y));
  const M=F.filter(x=>F.filter(y=>cover(x,y)).length===1);
  const LX=new Map([[0,0]]);
  for(const x of sorted.slice(1))LX.set(x,1+Math.max(...F.filter(y=>cover(y,x)).map(y=>LX.get(y))));
  const E=F.map(x=>M.reduce((m,y,i)=>m|(!subset(x,y)?1<<i:0),0));
  assert.equal(new Set(E).size,F.length);
  const A=(1<<M.length)-1;
  const clauses=[];
  for(let s=1;s<A;++s) if(!E.includes(s)) {
    let union=0; for(const x of E)if(subset(x,s))union|=x;
    const mask=s&~union, pivot=mask&-mask;
    assert.ok(pivot);
    clauses.push([pivot,A^s]);
  }
  const accepted=Array.from({length:A+1},(_,x)=>x).filter(x=>clauses.every(([p,t])=>!(x&p)||(x&t)));
  assert.deepEqual(accepted,E.slice().sort((a,b)=>a-b));
  assert.deepEqual([LX.get(U),M.length,clauses.length],expected);
}
checkLattice([0,1,2,3,4,5,6,7],3,[3,3,0]);
checkLattice([0,3,5,6,7],3,[2,3,3]);  // M3, an abstract fanout with no good chain
checkLattice([0,1,3,6,7],3,[3,3,3]);  // N5, good fanout but not actual PN
function game(k) {
  // p=0; a_i=i; main d_i=2i, mate=2i+1; terminal z=2(k+1).
  const z=2*(k+1), N=z+1, pref=[], priority=[];
  for(let i=0;i<=k;++i) {
    pref[2*i]=[2*i+1,...(i===0?[]:i===1?[z]:[2*(i-1)]),2*i];
    pref[2*i+1]=[2*i,2*i+1];
    priority[2*i]=[2*i,...(i===0?[z]:[]),2*i+1];
    priority[2*i+1]=[2*i+1,2*i];
  }
  pref[z]=[0,2*k,z]; priority[z]=[z];
  const names=Array.from({length:N},(_,i)=>i);
  const rank=(l,i)=>i===-1? N+1 : (l.includes(i)?l.indexOf(i):N);
  // Complete priorities arbitrarily after the explicitly listed entries.
  for(let h=0;h<N;++h)priority[h].push(...names.filter(i=>!priority[h].includes(i)));
  const all=[];
  function generate(i,assigned,filled) {
    if(i===N){all.push(assigned.slice());return;}
    for(const h of [...pref[i],-1])if(h===-1||!(filled&(1<<h))){
      assigned.push(h);generate(i+1,assigned,h===-1?filled:filled|(1<<h));assigned.pop();
    }
  }
  generate(0,[],0);
  const V=all.map(mu=>{
    const holders=names.map(h=>mu.indexOf(h));
    let mask=0;
    for(let i=0;i<N;++i)if(pref[i].some(h=>rank(pref[i],h)<rank(pref[i],mu[i])&&holders[h]!==-1&&rank(priority[h],i)<rank(priority[h],holders[h])))mask|=1<<i;
    return mask;
  });
  // Test the standard vacancy-as-lowest convention as well as occupant-only
  // on perfect candidates; the latter is only an auxiliary robustness control.
  const WV=all.map((mu,j)=>{
    let mask=V[j];
    for(let i=0;i<N;++i)if(pref[i].some(h=>rank(pref[i],h)<rank(pref[i],mu[i])&&!mu.includes(h)))mask|=1<<i;
    return mask;
  });
  function good(VV, j) {
    const mu=all[j], old=VV[j];
    if(!old)return true;
    for(let w=0;w<all.length;++w) {
      const nu=all[w], viol=VV[w];
      const better=(n,m,i)=>rank(pref[i],n[i])<rank(pref[i],m[i]);
      if(names.some(i=>old&(1<<i)&&better(nu,mu,i))&&!names.some(i=>viol&(1<<i)&&better(mu,nu,i)))return false;
    }
    return true;
  }
  const expected=new Set();
  for(let S=0;S<(1<<(k+1));++S)if(S!==1){
    const mu=names.slice();
    for(let i=0;i<=k;++i)if(S&(1<<i))[mu[2*i],mu[2*i+1]]=[2*i+1,2*i];
    expected.add(mu.join());
  }
  const perfect=all.map((mu,j)=>mu.includes(-1)?-1:j).filter(j=>j>=0);
  // On admissible perfect candidates, enumerate all possible partial and complete corrections.
  const actual=perfect.filter(j=>good(V,j)).map(j=>all[j].join()).sort();
  assert.deepEqual(actual,[...expected].sort());
  assert.deepEqual(perfect.filter(j=>good(WV,j)).map(j=>all[j].join()).sort(),[...expected].sort());
  assert.deepEqual(all.filter((mu,j)=>good(WV,j)).map(mu=>mu.join()).sort(),[...expected].sort());
  console.log(JSON.stringify({k,applicants:N,allFeasible:all.length,perfect:perfect.length,priorityNeutralPerfect:actual.length}));
}
game(2);game(3);
for(let k=2;k<=8;++k){
 const U=(1<<(k+1))-1;
 const F=Array.from({length:U+1},(_,S)=>S).filter(S=>S!==1);
 assert.equal(F.length,(1<<(k+1))-1);
 const accepts=(S,T)=>!(S&1)||!!(S&T);
 for(let T=2;T<=U-1;T+=2)assert.ok(F.every(S=>accepts(S,T))===(T===U-1));
}
console.log("canonical basis: B3, M3, N5; sharp width: k=2..8");


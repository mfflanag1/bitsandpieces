'use strict';
const assert=require('node:assert/strict');
function market(l,mask){
 const I=['i','h','r'],O=['c','w'],P={h:['x1','c'],r:['w']};
 const Pr={c:['h','i'],w:['i','r','p'+l]};
 for(let t=1;t<=l;t++){
  const a='a'+t,b='b'+t,p='p'+t,g='g'+t,x='x'+t,z='z'+t,next=t===l?'w':'x'+(t+1);
  I.push(a,b,p);O.push(g,x,z);
  P[a]=[g,x];P[b]=[x,z];P[p]=mask&(1<<(t-1))?[next,z,g]:[z,next,g];
  Pr[g]=[p,'i',a];Pr[x]=[a,b,t===1?'h':'p'+(t-1),'i'];Pr[z]=[b,p,'i'];
 }
 for(const o of O)Pr[o].push(...I.filter(i=>!Pr[o].includes(i)));
 return {I,O,P,Pr};
}
function da({I,O,P,Pr}){
 const todo=I.slice(), k=Object.fromEntries(I.map(i=>[i,0])), H={};
 while(todo.length){
  const i=todo.shift(), o=P[i][k[i]++];
  if(o===undefined)continue;
  const j=H[o], rank=Pr[o];
  if(j===undefined||rank.indexOf(i)<rank.indexOf(j)){H[o]=i;if(j!==undefined)todo.push(j);}
  else todo.push(i);
 }
 const m=Object.fromEntries(I.map(i=>[i,null]));for(const o of O)if(H[o]!==undefined)m[H[o]]=o;return m;
}
function rank(P,i,o){return o===null?P[i].length:P[i].indexOf(o);}
function* dom(M,d,m={},used=new Set(),k=0){
 const {I,P}=M;if(k===I.length){yield {...m};return;}
 const i=I[k], r=rank(P,i,d[i]), cand=P[i].slice(0,r+1);
 if(d[i]===null)cand.push(null);
 for(const o of cand)if(o===null||!used.has(o)){
  m[i]=o;if(o!==null)used.add(o);
  yield* dom(M,d,m,used,k+1); if(o!==null)used.delete(o);
 }
}
function* reports(O,b,prev=[]){
 yield prev;
 if(b)for(const o of O)if(!prev.includes(o))yield* reports(O,b-1,[...prev,o]);
}

let rankProfiles=0, rankAlt=0, variants=0, resetProfiles=0, nontrivialExtension=0, seenExtension=0;
let seed=260927293;
const rng=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
const sum=a=>a.reduce((u,v)=>u+v,0);
const scores=(M,m,g)=>sum(M.I.map(i=>{
 const k=rank(M.P,i,m[i]);return k===0?0:-(g[i]+2*(k-1));
}));
for(let l=1;l<=5;l++){
 const mask=(1<<l)-1,gs=Array.from({length:l},(_,i)=>'g'+(i+1));
 const M=market(l,mask);M.P.i=['c',...gs,'w'];
 const d=da(M),all=[...dom(M,d)],target=all.filter(m=>m.i==='c');
 assert.equal(all.length,2**(l+1));assert.equal(target.length,1);rankProfiles++;
 for(let k=0;k<23;k++){
  const gaps=M.I.map(()=>1+rng(1000)).sort((a,b)=>a-b),g={};
  for(let t=1;t<=l;t++){g['b'+t]=gaps[t-1];g['p'+t]=gaps.at(-t);}
  let k0=l;
  for(const i of M.I.filter(i=>g[i]===undefined))g[i]=gaps[k0++];
  const top=scores(M,target[0],g);
  for(const m of all)if(m.i!=='c'){assert(top>scores(M,m,g));rankAlt++;}
  variants++;
 }
}
for(let l=1;l<=5;l++)for(const mask of [0,(1<<l)-1])for(let j=0;j<40;j++){
 const M=market(l,mask),gs=Array.from({length:l},(_,i)=>'g'+(i+1));
 let R=M.O.slice();for(let k=R.length-1;k>0;k--){const i=rng(k+1);[R[i],R[k]]=[R[k],R[i]];}
 R=R.slice(0,rng(R.length+1));
 // Explicitly require the all-active fixture with an extraneous last-block item.
 if(j===0)R=['c',...gs,'z'+l,'w'];
 M.P.i=R;
 const d=da(M),all=[...dom(M,d)];
 const reset={i:'w',h:'c',r:null};
 for(let t=1;t<=l;t++){reset['a'+t]='g'+t;reset['b'+t]='x'+t;reset['p'+t]='z'+t;}
 let start=d;
 if(all.some(m=>m.i==='c')){
  assert(all.some(m=>M.I.every(i=>m[i]===reset[i])));
  start=reset;
  if(j===0&&mask!==0)seenExtension++;
 }
 const E=[...dom(M,start)];
 const rs=m=>sum(M.I.map(i=>rank(M.P,i,m[i])));
 const best=E.reduce((a,b)=>rs(a)<=rs(b)?a:b);
 assert(best.i!=='c');assert.equal([...dom(M,best)].length,1);
 if(E.length>1&&start===reset)nontrivialExtension++;
 resetProfiles++;
}
assert(seenExtension>0&&nontrivialExtension>0);
console.log(JSON.stringify({rankProfiles,variants,rankAlt,resetProfiles,nontrivialExtension}));

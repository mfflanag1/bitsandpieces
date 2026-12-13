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
let checked=0,completions=0,attain=0,forced=0,rankCases=0,rankAlternatives=0;
for(let l=1;l<=2;l++)for(let mask=0;mask<(1<<l);mask++){
 const M=market(l,mask), gs=Array.from({length:l},(_,i)=>'g'+(i+1));
 const long=['c',...gs,'w'];
 for(const R of reports(M.O,l+2)){
  M.P.i=R;
  const d=da(M);let yes=false;
  for(const y of dom(M,d)){completions++;if(y.i==='c')yes=true;}
  if(yes){
    attain++;assert(R.includes('c')&&R.includes('w')&&gs.every(g=>R.includes(g)));
  }
  checked++;
 }
 M.P.i=long;
 const d=da(M);assert.equal(d.i,'w');assert.equal(d.h,'c');
 const D=[...dom(M,d)];
 assert(D.some(m=>m.i==='c'));
 const reset={i:'w',h:'c',r:null};
 for(let t=1;t<=l;t++){reset['a'+t]='g'+t;reset['b'+t]='x'+t;reset['p'+t]='z'+t;}
 assert(D.some(m=>M.I.every(i=>m[i]===reset[i])));
 assert.equal([...dom(M,reset)].length,1); // all global dominators would be found
 if(mask===(1<<l)-1){
  const top=D.find(m=>m.i==='c');
  assert.equal(D.filter(m=>m.i==='c').length,1);
  const sorted=m=>M.I.map(i=>rank(M.P,i,m[i])).sort((a,b)=>a-b);
  const base=sorted(top);
  for(const m of D.filter(m=>m.i!=='c')){
   const alt=sorted(m);
   assert(base.every((r,i)=>r<=alt[i]));
   assert(base.some((r,i)=>r<alt[i]));
   rankAlternatives++;
  }
  rankCases++;
 }
 forced++;
}
console.log(JSON.stringify({checked,completions,attain,forced,rankCases,rankAlternatives}));

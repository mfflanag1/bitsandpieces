// Independent replay: adjacency by pair scans and explicit cut coverage.
function exactReplay(missing, proof){
 const bad=new Set(missing.map(([i,j])=>i*8+j));
 const indices=s=>Array.from({length:8},(_,i)=>i).filter(i=>Math.floor(s/2**i)%2);
 const connects=s=>{
  const all=indices(s), seen=new Set(all.slice(0,1));
  for(const i of seen)for(const j of all)if(i!==j&&!bad.has(8*Math.min(i,j)+Math.max(i,j)))seen.add(j);
  return seen.size===all.length;
 };
 const valid=s=>connects(s)&&connects(255-s);
 const roots=new Map(proof.trees);
 let leaves=0,tight=0,nodes=0;
 function test(root,tree,path){
  nodes++;
  const [s,a,b]=tree;
  if(s===null){
   if(!Array.isArray(a)||!a.length||tree.length!==2)throw Error('empty certificate');
   const inds=new Set();
   let total=0n;const c=Array(8).fill(0n);
   for(const [k,w] of a){
    if(!Number.isSafeInteger(k)||k<0||k>=path.length||inds.has(k)||!Number.isSafeInteger(w)||w<=0)throw Error('invalid leaf coefficient');
    inds.add(k);const z=BigInt(w);total+=z;
    for(const i of indices(path[k]))c[i]+=z;
   }
   for(const i of indices(root))for(const j of indices(255-root)){
    if(10n*(c[i]+c[j])<9n*total)throw Error('false leaf');
   }
   if(indices(root).some(i=>indices(255-root).some(j=>10n*(c[i]+c[j])===9n*total)))tight++;
   leaves++;return;
  }
  if(!Number.isSafeInteger(s)||s<1||s>=255||!valid(s)||path.includes(s)||path.includes(255-s)||tree.length!==3)throw Error('invalid branching cut');
  test(root,a,[...path,s]);test(root,b,[...path,255-s]);
 }
 let rootsFound=0;
 for(let r=1;r<128;r++)if(!valid(r)){
  if(!roots.has(r))throw Error('missing root');
  test(r,roots.get(r),[]);rootsFound++;
 }
 if(rootsFound!==proof.trees.length)throw Error('extraneous root');
 return {rootsFound,nodes,leaves,tight};
}



function coverage(){
 const base='04 05 06 07 13 15 16 17 23 24 26 27 36 37 45 47 57 67'.split(' ');
 const pairs=Array.from({length:8},(_,i)=>Array.from({length:7-i},(_,k)=>[i,i+k+1])).flat();
 const missing=pairs.filter(([i,j])=>!base.includes(''+i+j));
 const counts=Array(8).fill(0), rows=Array.from({length:11},()=>[0,0,0,0]);let witnessCount=0;
 const card=s=>Array.from({length:8},(_,i)=>s>>i&1).reduce((a,b)=>a+b,0);
 const bySize=Array.from({length:9},(_,k)=>Array.from({length:256},(_,s)=>s).filter(s=>card(s)===k));
 for(let m=0;m<2**missing.length;m++){
  const comp=missing.filter((_,i)=>!(m>>i&1));
  const g=Array.from({length:8},()=>[]);
  for(const [i,j] of pairs)if(!comp.some(([a,b])=>a===i&&b===j)){g[i].push(j);g[j].push(i)}
  function connected(s){
   if(!s)return false;
   const visited=new Set([Math.log2(s&-s)]);
   for(const i of visited)for(const j of g[i])if(s>>j&1)visited.add(j);
   return visited.size===card(s);
  }
  const cuts=Array.from({length:254},(_,k)=>k+1).filter(s=>connected(s)&&connected(255-s));
  let k=3, terminals;
  scan:for(;k<=6;k++)for(const p of bySize[2])for(const q of bySize[k])if(!(p&q)&&!cuts.some(s=>(s&p)===p&&!(s&q))){terminals=[p,q];break scan}
  if(k<4)throw Error('base graph lost prior linkedness');
  if(terminals&&m!==0){
   const [p,q]=terminals;
   const w=Array.from({length:8},(_,i)=>p>>i&1?k:q>>i&1?(q&-q)===(1<<i)?k+1:1:0);
   function utility(s){return w.reduce((t,x,i)=>t+(s>>i&1)*x,0)}
   if(utility(p)!==2*k||utility(q)!==2*k||Math.max(...cuts.map(s=>Math.min(utility(s),utility(255-s))))!==2*k-1)
    throw Error('wrong sharpness witness '+m);
   witnessCount++;
  }
  counts[k]++;rows[card(m&255)+card(m>>8)][k-4]++;
 }
 if(JSON.stringify(counts.slice(4))!==JSON.stringify([519,453,51,1])||witnessCount!==1022)throw Error('wrong coverage');
 return {counts,rows,witnessCount};
}


const representatives={
  "C8": "01 12 23 34 45 56 67 07",
  "C6 P2": "01 12 23 34 45 05 67",
  "C5 C3": "01 12 23 34 04 56 67 57",
  "C3 C3 P2": "01 12 02 34 45 35 67",
  "C7 P1": "02 03 12 14 35 46 56"
};
const totals={rootsFound:0,nodes:0,leaves:0,tight:0};
for(const [name,e] of Object.entries(representatives)){
 const missing=e.split(' ').map(t=>[+t[0],+t[1]]);
 const proof=gen(missing);
 const result=exactReplay(missing,proof);
 require("node:fs").writeFileSync("certificate-"+name.replaceAll(" ","-")+".json",JSON.stringify(proof)+"\n");
 for(const k in totals)totals[k]+=result[k];
 console.log(name,result);
}
if(JSON.stringify(totals)!==JSON.stringify({rootsFound:66,nodes:66232,leaves:33149,tight:29014}))throw Error('unexpected certificate totals');
console.log(totals,coverage());


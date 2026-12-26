'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {types,gInfo,compKey,classif}=require('./types.cjs');
const catalogs={
  6:{'C3+C3':'n6-C3+C3-6-5.json','P1+P1+P4':'n6-P4+P1+P1-6-5.json'},
  7:{'C3+C3+P1':'n7-C3+C3+P1-8-7.json','C6+P1':'n7-C6+P1-8-7.json',
     'C5+P2':'n7-C5+P2-8-7.json','C3+P2+P2':'n7-C3+P2+P2-8-7.json',
     'C3+P4':'n7-C3+P4-6-5.json','C7':'n7-C7-6-5.json'}
};
let roots=0,nodes=0,leaves=0,tight=0;
function proof(n,name,o,file){
  const p=JSON.parse(fs.readFileSync(__dirname+'/'+file,'utf8'));
  assert.equal(compKey(n,p.missing),name);
  const F=(1<<n)-1, sets=new Set();
  for(const [i,j] of p.missing){
    assert(Number.isInteger(i)&&Number.isInteger(j)&&0<=i&&i<j&&j<n);
    sets.add(n*i+j);
  }
  assert.equal(sets.size,p.missing.length);
  const {M,T,trees}=p;
  assert.equal(M,2*(n-o.rank-1));assert.equal(T,M-1);
  const G=gInfo(n,p.missing), cuts=new Set(G.cuts);
  const found=new Set();
  function visit(r,t,path){
    nodes++;
    assert(Array.isArray(t));
    if(t[0]!==null){
      const q=t[0];
      assert(t.length===3&&Number.isInteger(q)&&q>0&&q<F&&cuts.has(q));
      assert(!path.includes(q)&&!path.includes(F^q));
      visit(r,t[1],[...path,q]);visit(r,t[2],[...path,F^q]);return;
    }
    assert(t.length===2&&Array.isArray(t[1])&&t[1].length);
    const pos=new Set();let z=0n;const coeff=Array(n).fill(0n);
    for(const [i,c] of t[1]){
      assert(Number.isInteger(i)&&i>=0&&i<path.length&&!pos.has(i));
      assert(Number.isSafeInteger(c)&&c>0);
      pos.add(i);z+=BigInt(c);
      for(const v of G.bits[path[i]])coeff[v]+=BigInt(c);
    }
    const minimum=s=>G.bits[s].map(i=>coeff[i]).reduce((a,b)=>a<b?a:b);
    const left=BigInt(M)*(minimum(r)+minimum(F^r)), right=BigInt(T)*z;
    assert(left>=right);leaves++;if(left===right)tight++;
  }
  for(const [r,t] of trees){
    assert(Number.isInteger(r)&&r>0&&r<(1<<(n-1))&&!found.has(r)&&!cuts.has(r));
    found.add(r);roots++;visit(r,t,[]);
  }
  for(let r=1;r<(1<<(n-1));r++)assert.equal(found.has(r),!cuts.has(r));
}
const runs=[];
for(const n of [6,7]){
  const F=(1<<n)-1, M=classif(n), seen=new Set();
  assert.deepEqual([...M.keys()].sort(),types(n).sort());
  // Independent labelled coverage: recursively add every complement edge,
  // pruning only degree >2 or an already-created 4-cycle.
  const edge=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edge.push([i,j]);
  let labelled=0;
  function census(i,e){
    const name=compKey(n,e);
    if(name===null)return;
    if(i===edge.length){labelled++;seen.add(name);return;}
    census(i+1,e);census(i+1,[...e,edge[i]]);
  }
  census(0,[]);
  assert.deepEqual([...seen].sort(),[...M.keys()].sort());
  const classes=Array(4).fill(0), maximal=[[],[],[],[]];
  let lower=0, properCuts=0;
  for(const [name,o] of M){
    const {bits,cuts,linked}=gInfo(n,o.e);classes[o.rank]++;
    assert(o.rank<=3);
    if(o.maximal)maximal[o.rank].push(name);
    const file=catalogs[n][name];
    assert.equal(Boolean(file),o.maximal&&(o.rank===2||(n===7&&o.rank===3)));
    if(file)proof(n,name,o,file);
    if(o.rank>1){
      const k=n-o.rank-1;
      assert(linked(k-1)[0]);
      const [pass,[a,b]]=linked(k);assert(!pass);
      const w=Array(n).fill(0);for(const i of bits[a])w[i]=k;
      let first=true;for(const i of bits[b]){w[i]=first?k+1:1;first=false;}
      assert.equal(w.reduce((x,y)=>x+y,0),4*k);
      const val=s=>bits[s].reduce((q,i)=>q+w[i],0);
      const score=s=>Math.min(val(s),4*k-val(s));
      assert.equal(Math.max(...bits.map((_,s)=>score(s))),2*k);
      assert.equal(Math.max(...cuts.map(score)),2*k-1);
      lower++;
    }
    properCuts+=cuts.length/2;
  }
  runs.push({n,labelledComplementGraphs:labelled,types:M.size,classes,maximal,lower,properCuts});
}
console.log(JSON.stringify({runs,roots,nodes,leaves,tight},null,2));

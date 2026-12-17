'use strict';
const assert=require('node:assert/strict');
let seed=0x20261217;
const rn=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
let graphCases=0,rootCases=0,sharp=0,connectedComplements=0;
const branchCounts={pair0:0,pair1Both:0,pair1One:0,pair2:0,tripleEdge:0,tripleIndependent:0};
let hardOneException=0,offsetTwoException=0;
const tested=[];
for(let n=8;n<=13;n++){
  const parts=[];
  function partition(rem,min,cur){
    if(!rem){parts.push(cur);return;}
    for(let size=min;size<=rem&&size<=n;size++)partition(rem-size,size,[...cur,size]);
  }
  partition(n,1,[]);
  for(const sizes of parts){
    const h=sizes.at(-1);
    if(h<3)continue;
    const seen=new Set();
    for(let variant=0;variant<(1<<sizes.length);variant++){
      const N=1<<n,F=N-1,k=n-3;
      const adj=Array.from({length:n},(_,i)=>F^(1<<i));
      let l=0;
      const del=(i,j)=>{adj[i]^=1<<j;adj[j]^=1<<i;};
      for(const [index,size] of sizes.entries()){
        for(let j=l+1;j<l+size;j++)del(j-1,j);
        if((variant&(1<<index))&&size>=3&&size!==4)del(l,l+size-1);
        l+=size;
      }
      const tag=adj.join(",");
      if(seen.has(tag))continue;
      seen.add(tag);
      const conn=new Uint8Array(N);
      for(let m=1;m<N;m++){
        let s=m&-m,q=s;
        while(q){const z=q&-q;q^=z;const add=(m&adj[31-Math.clz32(z)])&~s;s|=add;q|=add;}
        conn[m]=s===m;
      }
      const connectedCuts=[],disconnected=[];
      for(let m=1;m<F;m++){
        if(conn[m]&&conn[F^m]&&m<(F^m))connectedCuts.push(m);
        if(!conn[m])disconnected.push(m);
      }
      const evalWeights=(w)=>{
        const W=new Int32Array(N);
        for(let m=1;m<N;m++){const z=m&-m;W[m]=W[m^z]+w[31-Math.clz32(z)];}
        return connectedCuts.reduce((max,m)=>Math.max(max,Math.min(W[m],W[F^m])),0);
      };
      for(const m of disconnected){
        assert(conn[F^m]);
        const idx=Array.from({length:n},(_,i)=>i), S=idx.filter(i=>m&(1<<i)), U=idx.filter(i=>!(m&(1<<i)));
        const exc=U.filter(i=>S.some(j=>!(adj[i]&(1<<j))));
        const both=S.length===2&&exc.length===1&&!(adj[exc[0]]&m);
        const kind=S.length===3
          ? (S.some(i=>adj[i]&m)?'tripleEdge':'tripleIndependent')
          : (exc.length===1?(both?'pair1Both':'pair1One'):'pair'+exc.length);
        branchCounts[kind]++;
        const K=20*k;
        const verify=w=>{
          for(const side of [S,U]) assert.equal(side.reduce((sum,i)=>sum+w[i],0),K);
          assert(evalWeights(w)>=K-10,JSON.stringify({n,sizes,variant,S,w:[...w]}));
          rootCases++;
        };
        const distribute=(w,a,total,base)=>{
          assert(total>=a.length*base);
          for(const i of a)w[i]=base;
          let spare=total-a.length*base;
          for(let j=0;j<spare;j++)w[a[j%a.length]]++;
        };
        for(let rep=0;rep<6;rep++){
          const w=new Int32Array(n);
          for(const side of [S,U]){
            if(rep===0)distribute(w,side,K,0);
            else for(let j=0;j<K;j++)w[side[rn(side.length)]]++;
          }
          verify(w);
        }
        if(kind==='pair1One'){
          const e=exc[0],v=S.find(i=>adj[e]&(1<<i)),x=S.find(i=>i!==v);
          const w=new Int32Array(n);
          w[e]=5*k;w[x]=2*k;w[v]=K-w[x];
          distribute(w,U.filter(i=>i!==e),K-w[e],11);
          assert(w[v]>K-w[e]+10);
          verify(w);hardOneException++;
        }
        if(kind==='pair2'){
          const w=new Int32Array(n);
          w[exc[0]]=7;w[exc[1]]=11;
          distribute(w,U.filter(i=>!exc.includes(i)),K-18,11);
          for(let a=1;a<=K;a+=7){
            w[S[0]]=a;w[S[1]]=K-a;verify(w);offsetTwoException++;
          }
        }
      }
      const v=adj.findIndex((a,i)=>{
        let t=F^a^(1<<i);return !!(t&(t-1));
      });
      const missing=F^adj[v]^(1<<v),x=31-Math.clz32(missing&-missing),
        y=31-Math.clz32(missing^(1<<x));
      const w=new Int32Array(n).fill(1);
      w[v]=w[x]=k;w[y]=0;
      w[w.findIndex(z=>z===1)]=k+1;
      assert.equal(evalWeights(w),2*k-1);
      sharp++;
      if(sizes.length===1)connectedComplements++;
      graphCases++;
    }
  }
  tested.push(n);
}
console.log(JSON.stringify({vertices:tested,graphCases,rootCases,sharp,connectedComplements,branchCounts,hardOneException,offsetTwoException},null,2));

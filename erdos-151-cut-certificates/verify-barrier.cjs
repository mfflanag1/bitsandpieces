const pop=x=>x?1+pop(x&(x-1)):0;
function small(n,edges){
 const adj=Array(n).fill(0);for(const [i,j] of edges){adj[i]|=1<<j;adj[j]|=1<<i;}
 const all=(1<<n)-1,cl=[];
 for(let s=1;s<=all;s++){
  let max=all,valid=true;
  for(let i=0;i<n;i++)if(s>>i&1){if((s&~(1<<i)&~adj[i])!==0)valid=false;max&=adj[i];}
  if(valid&&!max)cl.push(s);
 }
 return {adj,all,cl,edges,n};
}
const edges=n=>{let a=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a.push([i,j]);return a;};
const maxf=(G,includeSingleton,w=Array(G.n).fill(1))=>{
 let best=0;
 for(let s=0;s<=G.all;s++){
  if(G.cl.some(c=>(includeSingleton||pop(c)>1)&&(s&c)===c))continue;
  let v=0;for(let i=0;i<G.n;i++)if(s>>i&1)v+=w[i];
  if(v>best)best=v;
 }
 return best;
};
function ind(G,mask){
 const ids=Array.from({length:G.n},(_,i)=>i).filter(i=>mask>>i&1);
 return small(ids.length,G.edges.filter(([i,j])=>(mask>>i&1)&&(mask>>j&1)).map(([i,j])=>[ids.indexOf(i),ids.indexOf(j)]));
}
const enumg=n=>{const e=edges(n);return Array.from({length:1<<e.length},(_,z)=>small(n,e.filter((_,i)=>z>>i&1)));};

function tuples(n,k=3){if(!n)return [[]];return tuples(n-1,k).flatMap(row=>Array.from({length:k},(_,v)=>[v,...row]));}
function masks(c){return [1,2].map(j=>c.reduce((z,v,i)=>z|((v===j?1:0)<<i),0));}
function profile(G,P){
 const local=G.cl.filter(cl=>pop(cl)>=2&&!P.some(s=>(cl&s)===cl));
 const maximal=P.map(s=>{const A=ind(G,s);const pos=Array.from({length:G.n},(_,i)=>i).filter(i=>s>>i&1);return A.cl.map(c=>pos.reduce((m,k,i)=>m|(((c>>i)&1)<<k),0));});
 let ans=[0,0,0,0];
 for(let s=0;s<=G.all;s++){
  if(local.some(cl=>(cl&s)===cl))continue;
  let pass=maximal.reduce((t,A,i)=>t|((A.every(c=>(c&s)!==c)?1:0)<<i),0);
  for(let t=0;t<4;t++)if((t&pass)===t)ans[t]=Math.max(ans[t],pop(s));
 }
 return ans;
}

const G=small(7,[[2,4],[2,5],[3,5],[4,6],[0,2],[0,6],[1,3],[1,4]]);
const orient=[[[1,2],[1,2,2,0,1],ind(G,3),ind(G,124)],[[1,2,2,0,1],[1,2],ind(G,124),ind(G,3)]];
const cap=maxf(G,false);let count=0, actualSucceed=0;
for(const [cp,cq,P,Q] of orient){const mp=masks(cp), mq=masks(cq),a=profile(P,mp),b=profile(Q,mq);
for(let x=0;x<P.n;x++)for(let y=0;y<P.n-x;y++){
  let e=[...Q.edges];for(let h=0;h<x+y;h++)for(let j=0;j<Q.n;j++)if(cq[j]===(h<x?1:2))e.push([j,Q.n+h]);
  const t=maxf(small(Q.n+x+y,e),false);
  for(let s=0;s<4;s++){const del=((s&1)?mp[0]:0)|((s&2)?mp[1]:0),r=maxf(ind(P,P.all^del),false),loss=pop(del)-x-y;count++;if(r+t<=cap&&loss<=Math.min(r,t))actualSucceed++;}
}
}
console.log({cap,count,actualSucceed,triangles:G.cl.filter(c=>pop(c)>=3).length});

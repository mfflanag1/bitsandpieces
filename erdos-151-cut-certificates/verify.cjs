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
let cases=0, markers=0, exactMarkers=0, certificate=0, positiveGluing=0, splitPrimeCertificates=0, needsMarkers=0, fixture=null;
function splitPrime(G){
 for(let s=1;s<G.all;s++){
  if(pop(s)<2||pop(G.all^s)<2)continue;
  let slices=new Set(G.adj.filter((_,i)=>s>>i&1).map(d=>d&(G.all^s)).filter(x=>x));
  if(slices.size<=1)return false;
 }
 return true;
}
function verify(n,p,P,Q,cp,cq,GP,GQ){
 const q=n-p, e=[...GP.edges,...GQ.edges.map(([i,j])=>[i+p,j+p])];
 for(let i=0;i<p;i++)for(let j=0;j<q;j++)if(cp[i]&&cp[i]===cq[j])e.push([i,p+j]);
 const G=small(n,e), bp=profile(GP,P),bq=profile(GQ,Q);
 const d=maxf(G,false),pred=Math.max(...bp.map((f,s)=>f+bq[3^s]));
 if(d!==pred)throw Error("cut formula");
 cases++;let cert=false, positive=false, without=false, chosen=null;
 for(let x=0;x<p;x++)for(let y=0;y<p-x;y++){
  let ez=[...GQ.edges];for(let h=0;h<x+y;h++)for(let j=0;j<q;j++)if(cq[j]===(h<x?1:2))ez.push([j,q+h]);
  const M=small(q+x+y,ez),t=Math.max(...bq.map((a,s)=>a+((s&1)?x:0)+((s&2)?y:0)));
  const actual=maxf(M,false);
  if(actual>t||(x>0&&y>0&&actual!==t))throw Error("markers");
  markers++;if(actual===t)exactMarkers++;
  for(let s=0;s<4;s++){
   const del=((s&1)?P[0]:0)|((s&2)?P[1]:0),r=bp[s],loss=pop(del)-x-y;
   if(maxf(ind(GP,GP.all^del),false)>r)throw Error("remainder");
   if(r+t<=d&&loss<=Math.min(r,t)){cert=true;if(x+y===0)without=true;if(loss>0)positive=true;chosen={x,y,s,r,t,loss};}
  }
 }
 if(cert){certificate++;if(positive)positiveGluing++;
  if(splitPrime(G)){splitPrimeCertificates++;if(!without){needsMarkers++;if(!fixture)fixture={n,p,cp,cq,e,bp,bq,d,chosen};}}
 }
}
for(let n=4;n<=6;n++)for(let p=2;p<=n-2;p++){
 const q=n-p, PP=tuples(p).filter(c=>c.includes(1)&&c.includes(2)), QQ=tuples(q).filter(c=>c.includes(1)&&c.includes(2));
 const gg=enumg(p),hh=enumg(q);
 for(const cp of PP)for(const cq of QQ)for(const GP of gg)for(const GQ of hh)verify(n,p,masks(cp),masks(cq),cp,cq,GP,GQ);
}
console.log({cases,markers,exactMarkers,certificate,positiveGluing,splitPrimeCertificates,needsMarkers,fixture});

function lp(A,b,c){
 const eps=1e-8,m=b.length,n=c.length;
 const B=Array(m),N=Array(n+1),D=Array.from({length:m+2},()=>new Float64Array(n+2));
 for(let i=0;i<m;i++)for(let j=0;j<n;j++)D[i][j]=A[i][j];
 for(let i=0;i<m;i++){B[i]=n+i;D[i][n]=-1;D[i][n+1]=b[i]}
 for(let j=0;j<n;j++){N[j]=j;D[m][j]=-c[j]}
 N[n]=-1;D[m+1][n]=1;
 function pivot(r,s){
  const inv=1/D[r][s];
  for(let i=0;i<m+2;i++)if(i!==r)for(let j=0;j<n+2;j++)if(j!==s)D[i][j]-=D[r][j]*D[i][s]*inv;
  for(let j=0;j<n+2;j++)if(j!==s)D[r][j]*=inv;
  for(let i=0;i<m+2;i++)if(i!==r)D[i][s]*=-inv;
  D[r][s]=inv;[B[r],N[s]]=[N[s],B[r]];
 }
 function simplex(phase){
  const x=phase===1?m+1:m;
  for(let it=0;it<20000;it++){
   let s=-1,r=-1;
   for(let j=0;j<=n;j++)if(!(phase===2&&N[j]===-1))if(s===-1||D[x][j]<D[x][s]-eps||(Math.abs(D[x][j]-D[x][s])<=eps&&N[j]<N[s]))s=j;
   if(D[x][s]>=-eps)return true;
   for(let i=0;i<m;i++)if(D[i][s]>eps){
    if(r===-1)r=i;
    else {const f=D[i][n+1]/D[i][s],g=D[r][n+1]/D[r][s];if(f<g-eps||(Math.abs(f-g)<=eps&&B[i]<B[r]))r=i}
   }
   if(r===-1)return false;
   pivot(r,s);
  }
  throw Error('pivot timeout')
 }
 let r=0;for(let i=1;i<m;i++)if(D[i][n+1]<D[r][n+1])r=i;
 if(D[r][n+1]<-eps){
  pivot(r,n);
  if(!simplex(1)||Math.abs(D[m+1][n+1])>eps)return null;
  r=B.indexOf(-1);
  if(r!==-1){let s=-1;for(let j=0;j<=n;j++)if(Math.abs(D[r][j])>eps&&(s===-1||N[j]<N[s]))s=j;if(s!==-1)pivot(r,s)}
 }
 if(!simplex(2))throw Error('unbounded');
 const x=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)x[B[i]]=D[i][n+1];
 return [D[m][n+1],x];
}

const R=255, V=Array.from({length:8},(_,i)=>i), mask=e=>1<<e, bit=(s,i)=>s>>i&1, vec=Array.from({length:256},(_,s)=>V.map(i=>bit(s,i)));
function cutsFromMissing(missing){
 const a=Array.from({length:8},(_,i)=>255^(1<<i));
 for(const [i,j] of missing){a[i]^=1<<j;a[j]^=1<<i}
 const conn=s=>{let seen=0,t=s&-s;while(t){seen|=t;let n=0;for(const i of V)if(bit(t,i))n|=a[i];t=n&s&~seen}return seen===s}
 return Array.from({length:127},(_,i)=>i+1).filter(s=>conn(s)&&conn(R^s))
}
function gen(missing){
const cuts=cutsFromMissing(missing), roots=Array.from({length:127},(_,i)=>i+1).filter(s=>!cuts.includes(s));
let nodes=0,leaves=0,maxdepth=0,largeDenom=0;
const obj=Array(9).fill(0);obj[8]=1;
const trees=roots.map(root=>{
 const pairs=V.flatMap(i=>V.flatMap(j=>bit(root,i)&&!bit(root,j)?[[i,j]]:[])), rows=[vec[root],vec[R^root]];
 const clamp=rows.flatMap(r=>[[...r,0],[...r.map(x=>-x),0]]);
 function cert(path){
  const a=pairs.map(([i,j])=>path.map(s=>-bit(s,i)-bit(s,j))), unit=path.map(()=>1);
  const out=lp([...a,unit,unit.map(x=>-x)],[...pairs.map(()=>-.9),1,-1],path.map(()=>0));
  if(!out)throw Error('no dual '+JSON.stringify({path,root}));
  const xs=out[1];
  for(let d=1;d<=20000;d++){
   const z=xs.map(x=>Math.round(d*x));
   if(z.some(t=>t<0)||z.reduce((u,v)=>u+v,0)!==d)continue;
   if(pairs.every(([i,j])=>10*z.reduce((u,t,k)=>u+t*(bit(path[k],i)+bit(path[k],j)),0)>=9*d)){
    largeDenom=Math.max(largeDenom,d);
    return z.flatMap((t,i)=>t?[[i,t]]:[]);
   }
  }
  throw Error('no exact dual');
 }
 function search(path, used){
  nodes++;maxdepth=Math.max(maxdepth,path.length);
  const out=lp([...clamp,[0,0,0,0,0,0,0,0,1],...path.map(s=>[...vec[s],1])],[10,-10,10,-10,10,...path.map(()=>9)],obj);
  if(!out||out[0]<1e-7){leaves++;return [null,cert(path)]}
  const x=out[1];let best=-1,y=-1;
  for(const s of cuts)if(!used.has(s)){
   const v=V.reduce((acc,i)=>acc+x[i]*bit(s,i),0), mz=Math.min(v,20-v);
   if(mz>y){y=mz;best=s}
  }
  if(y<9-1e-7)throw Error('new lower witness '+JSON.stringify({root,x,missing,y,path}));
  if(best<0)throw Error('no cuts');
  used.add(best);
  const branch=[best,search([...path,best],used),search([...path,R^best],used)];
  used.delete(best);
  return branch;
 }
 return [root,search([],new Set())];
});
return {stats:{roots:roots.length,cuts:cuts.length,nodes,leaves,maxdepth,largeDenom},trees};
}




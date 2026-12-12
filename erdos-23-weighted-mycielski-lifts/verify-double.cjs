"use strict";
const assert=(x,m)=>{if(!x)throw Error(m);};
const cycle=n=>({n,E:Array.from({length:n},(_,i)=>[i,(i+1)%n])});
function lift(G){const {n,E}=G;return {n:2*n+1,E:[...E,...E.flatMap(([i,j])=>[[i,j+n],[i+n,j]]),...Array.from({length:n},(_,i)=>[n+i,2*n])]};}
const sum=A=>A.reduce((x,y)=>x+y,0n);
const eWeight=(G,w)=>sum(G.E.map(([i,j])=>w[i]*w[j]));
const cutCost=(G,w,x)=>sum(G.E.map(([i,j])=>x[i]===x[j]?w[i]*w[j]:0n));
function isTriangleFree(G){let A=Array.from({length:G.n},()=>new Set());for(const [i,j] of G.E){A[i].add(j);A[j].add(i);}return G.E.every(([i,j])=>[...A[i]].every(k=>!A[j].has(k)));}
const G0=cycle(5),G1=lift(G0),G2=lift(G1);
assert([G0,G1,G2].every(isTriangleFree),"triangle-free templates");
function backwards(w){let n=(w.length-1)/2,p=w.slice(0,n),q=w.slice(n,2*n),a=w[2*n],s=p.map((x,i)=>x+q[i]);return{p,q,a,s};}
function liftSign(x,q){const Q=sum(q),z0=sum(q.filter((_,i)=>x[i]===0));return [...x,...x,z0<=Q-z0?0:1];}
function liftProof(G,H,w,W,x){
 const {p,q,a,s}=backwards(W),S=sum(s),Q=sum(q);
 assert(s.every((z,i)=> z===w[i]),"base weights");
 assert(q.every((z,i)=>100n*z>=49n*s[i])&&100n*Q<=51n*S&&250n*a<=13n*S,"weight box");
 assert(25n*cutCost(G,s,x)<=S*S,"base cut");
 const X=liftSign(x,q),m=cutCost(H,W,X),cl=sum(q.filter((_,i)=>x[i]===X.at(-1)));
 const saved=sum(G.E.map(([i,j])=>x[i]===x[j]?q[i]*q[j]:0n));
 assert(m===cutCost(G,s,x)-saved+a*cl,"literal lift identity");
 assert(25n*m<=sum(W)**2n,"sharp cut");
 return X;
}
function baseSign(w){
 let e=G0.E.map(([a,b])=>w[a]*w[b]);let k=e.indexOf(e.reduce((a,b)=>a<b?a:b)),out=[];
 for(let t=0;t<5;t++)out[(k+1+t)%5]=t%2;
 assert(cutCost(G0,w,out)===e[k],"minimum edge cut");
 return out;
}

const W=67200n, base=[W/5n,W/5n,W/5n,W/5n,W/5n];
const x0=baseSign(base), b0=cutCost(G0,base,x0), e=eWeight(G0,base);
const us=[0n,W/100n,W/10n,3n*W/10n,W/2n,W,2n*W,5n*W,11n*W,25n*W];
const rs=[0n,W/100n,W/10n,11n*W/32n-1n,11n*W/32n,11n*W/32n+1n,16n*W/21n-1n,16n*W/21n,16n*W/21n+1n,W-1n,W,W+1n,5n*W,25n*W];
let pairs=0,chosenA=0,chosenB=0;
for(const u of us)for(const r of rs){
 const w1=[...base,...base,u],w2=[...w1,...w1,r],N=sum(w2);
 const A1=liftSign(x0,base),A2=liftSign(A1,w1),A=cutCost(G2,w2,A2);
 assert(2n*A<=18n*b0+3n*u*W+r*(2n*W+u),"double paired cut upper bound");
 const B1=Array.from({length:G1.n},(_,i)=>i>=G0.n&&i<2*G0.n?1:0),y=[...B1,...B1,0];
 for(let i=0;i<G0.n;i++)y[G1.n+i]=1;
 if(r>W)y[2*G1.n-1]=1;
 const B=cutCost(G2,w2,y);
 assert(B===3n*e+u*(r>W?W:r),"alternate cut identity");
 assert(25000n*(A<B?A:B)<=999n*N*N,"uniform slack");
 if(A<B)chosenA++;else chosenB++;
 pairs++;
}
const disc=2163n**2n-4n*3400n*423n;
const discAfterMinusNine=2163n**2n-4n*3400n*(423n-72n);
assert(disc===-1074231n&&discAfterMinusNine<0n,"quadratic minimum greater than nine");
assert((11n*11n)*10n>32n*32n,"small endpoint slack");
assert(128n*16n-44n*21n-25n*21n>0n,"mid interval gap");
assert(10001n**2n*999n<9999n**2n*1000n,"independent perturbation slack");
console.log({pairs,chosenA,chosenB,disc:String(disc),discAfterMinusNine:String(discAfterMinusNine)});

function line(lambda,s,N=220,H=8) {
 const f=new Float64Array(H+1),g=new Float64Array(H+1);
 const step=lambda/N;
 let x=1,y=Math.exp(step);
 let u=new Float64Array(H),v=new Float64Array(H);
 for(let h=0;h<=H;h++)g[h]=h;
 for(let i=1;i<=N;i++){
  x*=y;
  for(let h=0;h<H;h++){
   if((1-s)*f[h+1]>s*g[h+1]){u[h]+=step*f[h+1];v[h]+=step*g[h+1];}
   f[h]=x-1+u[h];g[h]=h+v[h];
  }
  f[H]=x-1;
 }
 return [f[0]/(x*lambda),1-(f[0]+g[0])/(x*lambda)];
}
function best(lambda,N,H){
 let lo=0,hi=1;
 for(let f=0;f<16;f++){let s=(lo+hi)/2;if(line(lambda,s,N,H)[1]<0)lo=s;else hi=s;}
 return [(hi+lo)/2,line(lambda,lo,N,H),line(lambda,hi,N,H),lo,hi];
}

const S=10n**18n,D=2n**22n, ceil=(a,b)=>(a+b-1n)/b, target=8244n*S/10000n, min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
function exact(m,NN,H,ss){
 const N=BigInt(NN),d=D*N, e=[S,S];let xn=1n,xd=1n,fact=1n;
 for(let k=1n;k<=7n;k++){xn*=m;xd*=d;fact*=k;e[0]+=S*xn/(xd*fact);e[1]+=ceil(S*xn,xd*fact);}
 e[1]+=ceil(2n*S*xn*m,xd*fact*d*8n);
 let el=S,eh=S,U=Array(H+1).fill(0n),V=Array.from({length:H+1},(_,h)=>S*BigInt(h)),u=Array(H).fill(0n),v=[...u];
 for(let j=0;j<NN;j++){
  el=el*e[0]/S;eh=ceil(eh*e[1],S);
  for(let h=0;h<H;h++){
   if((1000000n-ss)*U[h+1]>ss*V[h+1]){u[h]+=m*U[h+1]/d;v[h]+=ceil(m*V[h+1],d);}
   U[h]=el-S+u[h];V[h]=S*BigInt(h)+v[h];
  }
  U[H]=el-S;
 }
 return [U[0]*D*S/(m*eh),ceil(V[0]*D*S,m*el)];
}
function bound(m,N,H,sc){
 const [a,aa]=exact(m,N,H,BigInt(Math.max(0,Math.floor(1e6*(sc-.0009)))));
 const [b,bb]=exact(m,N,H,BigInt(Math.min(1e6,Math.ceil(1e6*(sc+.0009)))));
 let r=min(max(a,b),S-min(aa,bb));
 if(a>b&&S-a-aa<S-b-bb&&a-b<=a+aa-b-bb){
  const d=a+aa-b-bb,v=a*d+(S-a-aa)*(a-b);
  r=min(r,v/d);
 }else if(b>a&&S-b-bb<S-a-aa&&b-a<=b+bb-a-aa){
  const d=b+bb-a-aa,v=b*d+(S-b-bb)*(b-a);
  r=min(r,v/d);
 }
 return r;
}
let covered=0n;
let count=0,pass=0,splits=0,effort=0,least=2n*S,maxN=0,worst=null;
const todo=[[31n*D/64n,11n*D]];
while(todo.length){
 const [l,r]=todo.pop(),m=(l+r)/2n,B=ceil(S*max(m-l,r-m),D);
 const lambda=Number(m)/Number(D);
 let done=false;
 const H=lambda<3.3?8:16;
 let N=B>S/100n?144:B>S/1000n?288:B>S/5000n?1100:3000;
 while(N<=12000){
  const [sc,[a,b],[c,d]]=best(lambda,N,H);
  const float=Math.max(a+b*sc,c+d*sc);
  if(Math.round(float*1e9)<824400000+Number(B)/1e9-500&&B>S/25000n){break;}
  const v=bound(m,N,H,sc); count++;effort+=N*H*2;
  if(v-B>=target){covered+=r-l;pass++;maxN=Math.max(maxN,N);if(v-B<least){least=v-B;worst=[lambda,N,sc];}done=true;break;}
  if(B>S/25000n)break;
  N*=2;
 }
 if(!done){if(r-l<50n)throw Error('resolution '+[lambda,Number(B)/1e18]);splits++;todo.push([l,m],[m,r]);}
}
if(covered!==11n*D-31n*D/64n||least<target||pass!==splits+1)throw Error('coverage or bound');
console.log({count,pass,splits,effort,least:String(least),maxN,worst,covered:String(covered)});

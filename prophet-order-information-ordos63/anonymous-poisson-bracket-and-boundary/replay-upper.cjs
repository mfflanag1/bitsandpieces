function proof(n,Lnum=16112n,Lden=10000n,snum=45639n,sden=100000n,E=100000000n){
 const S=10n**24n,N=BigInt(n),a=Lnum,b=N*Lden+a,c=snum,d=sden,q=b-a,r=E-1n;
 const H=16,HH=BigInt(H),ceil=(x,y)=>(x+y-1n)/y;
 // (1-p)^(n-1) >= exp[-(n-1)*p/(1-p)] > 1/6 when λ <= 5/3.
 // e^(5/3)<6 follows from Taylor through five plus twice term six.
 if(3n*Lnum>5n*Lden)throw Error("tail rate");
 if(6n*a*(N-1n)*(d-c)*E>b*c*HH*r)throw Error("cap");
 let u=Array(H+1).fill(0n),v=[...u];
 const JD=d*E,JL=S*(JD-c*r)/JD,JU=ceil(S*(JD-c*r),JD),B=b*d*E;
 for(let k=n-1;k>=0;k--){
  const t=BigInt(n-1-k),base=S*c*t*a*E,delta=S*c*r*b;
  for(let h=0;h<=Math.min(k,H);h++){
   const x=base+delta*BigInt(h+1),sl=x/B,sh=ceil(x,B);
   let al=h===H?sl:a*u[h+1]/b,ah=h===H?sh:ceil(a*v[h+1],b);
   u[h]=JL+q*u[h]/b+(sl>al?sl:al);
   v[h]=JU+ceil(q*v[h],b)+(sh>ah?sh:ah);
  }
 }
 return [n,String(u[0]/N),String(ceil(v[0],N)),String(S)];
}

function full(n,Lnum,Lden,c,d,E){
 const a=Lnum,b=BigInt(n)*Lden+a;
 function powers(x){const z=[1n];for(let i=1;i<=n;i++)z.push(z[i-1]*x);return z;}
 const pa=powers(a),pz=powers(b-a),pb=powers(b),v=Array(n+1).fill(0n);
 const m=(k,h)=>pa[h]*pz[k-h]*pb[n-k];
 for(let k=n-1;k>=0;--k)for(let h=0;h<=k;h++){
  const stop=c*(E*BigInt(n-k-1)*m(k+1,h+1)+BigInt(h+1)*(E-1n)*m(k,h));
  v[h]=(d*E-c*E+c)*m(k,h)+v[h]+(stop>v[h+1]?stop:v[h+1]);
 }
 return [v[0],BigInt(n)*pb[n]*d*E];
}
function audit(){
 let t=0;
 for(const n of [3,4,9,17,24,41,60,89])for(const ln of [73n,119n,161n])for(const s of [431n,456n,678n])for(const E of [327n,100000000n]){
  const x=[n,ln,100n,s,1000n,E];
  const [a,b]=full(...x),[_,l,u,S]=proof(...x);
  if(a*BigInt(S)<BigInt(l)*b||a*BigInt(S)>BigInt(u)*b)throw Error('bound fixture');
  t++;
 }
 console.log({exactFullTriangleMatches:t});
}

function continuum(n,lambdaNum=16112n,lambdaDen=10000n,sNum=45639n,sDen=100000n,E=100000000n){
 const S=10n**25n,N=BigInt(n),c=sNum,d=sDen,r=E-1n, a=lambdaNum,b=lambdaDen*N,H=5,Ceil=(x,y)=>(x+y-1n)/y,M=x=>x>0n?x:0n;
 let LL=S,UU=S, x=1n,y=1n,f=1n;
 for(let k=1n;k<=6n;k++){x*=a;y*=b;f*=k;LL+=S*x/(y*f);UU+=Ceil(S*x,y*f);}
 UU+=Ceil(2n*S*x*a,y*f*b*7n);
 let el=S,eu=S;
 const l=[],u=[], C=Array(H).fill(0n),D=[...C], cl=[],cu=[];
 for(let h=0;h<H;h++){const z=S*c*r*BigInt(h);cl[h]=-Ceil(z,d*E);cu[h]=-z/(d*E); l[h]=cl[h];u[h]=cu[h];}
 for(let j=0;j<n;j++){
  el=el*LL/S;eu=Ceil(eu*UU,S);
  const B=(d-c)*(el-S)/d,A=Ceil((d-c)*(eu-S),d);
  for(let h=0;h<H;h++){if(h+1<H)C[h]+=a*M(l[h+1])/b;l[h]=cl[h]+B+C[h];}
  for(let h=H-1;h>=0;h--){if(h+1<H)D[h]+=Ceil(a*M(u[h+1]),b);u[h]=cu[h]+A+D[h];}
 }
 if((d-c)*(eu-S)*E>=S*c*r*BigInt(H))throw Error('H closure');
 if(l[0]<0n)throw Error('sign');
 return [n,String(S*c/d+S*l[0]*lambdaDen/(a*eu)),String(Ceil(S*c,d)+Ceil(S*u[0]*lambdaDen,a*el)),String(S)];
}

audit();
const r=proof(140000), s=proof(1000000), z=continuum(2000000);
if(BigInt(r[2])*1000000n>=824634n*BigInt(r[3])||
   BigInt(s[2])*100000000n>=82463313n*BigInt(s[3])||
   BigInt(z[2])*100000000n>=82463312n*BigInt(z[3]))throw Error('threshold failed');
console.log({r,s,z});

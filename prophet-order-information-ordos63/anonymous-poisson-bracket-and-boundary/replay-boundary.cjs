let states=0,cases=0;
for(const [a,b] of [[1n,2n],[3n,10n],[1n,19n],[13n,14n]])
for(const [c,d] of [[1n,3n],[4n,9n],[9n,10n]])
for(const E of [2n,17n,100000000n]){
 const r=E-1n, q=b-a, max0=x=>x>0n?x:0n, M=72;
 let row=Array.from({length:M+1},(_,h)=>-c*BigInt(h)*r*b), bt=1n,qt=1n;
 for(let t=1;t<=30;t++){
  bt*=b; qt*=q;
  row=row.slice(0,-1).map((v,h)=>(d-c)*E*a*bt+q*v+a*max0(row[h+1]));
  for(let h=0;h<row.length;h++){
   const g=b*((d-c)*E*(bt-qt)-c*BigInt(h)*r*qt);
   if((g>0n)!==(row[h]>0n)||g<=0n&&row[h]!==g)throw Error('boundary mismatch');
   states++;
  }
 }
 cases++;
}
if(cases!==36||states!==62100)throw Error('state coverage');
console.log({cases,states});

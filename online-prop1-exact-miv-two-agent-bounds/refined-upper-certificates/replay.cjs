function check(ok,tag){if(!ok)throw Error(tag);}
function verify(D,p,q,K,expected, brute=false){
 const c=2*q-p,h0=(6*q-3*p)*D,l0=(4*q-3*p)*D;
 let row=new Int32Array(0), inspected=0,valid=0, pair=[];
 const at=(F,h)=>h<0?Infinity:(F[h]??-1);
 for(let r=1;r<=K;r++){
  const G=new Int32Array(row.length+p*D);
  for(let h=0;h<G.length;h++){
   let f=-1,A=0,B=0;
   for(let a=0;a<=D;a++){
    const U=at(row,h+c*a),V=at(row,h-p*a);
    let b=Math.max(0,Math.min(D,Math.floor((V-U)/(2*q))));
    const vb=Math.min(U+p*b,V-c*b);
    if(vb>f){f=vb;A=a;B=b;}
    if(b<D){const w=Math.min(U+p*(b+1),V-c*(b+1));if(w>f){f=w;A=a;B=b+1;}}
   }
   if(brute){
    let f0=-1;
    for(let a=0;a<=D;a++)for(let b=0;b<=D;b++){
     const t=Math.min(at(row,h+c*a)+p*b,at(row,h-p*a)-c*b);
     if(t>f0)f0=t;
    }
    check(f0===f,"brute row mismatch");
   }
   if(f>=0){
    check(A>=0&&A<=D&&B>=0&&B<=D,"invalid action");
    // Direct recipient cases, entirely independent of the intersection rounding.
    for(const [x,y] of [[h+c*A,f-p*B],[h-p*A,f+c*B]])
     check(x<0||y<0||y<=at(row,x),"not a two-child witness");
    valid++;
   }
   G[h]=f;inspected++;
  }
  let tail=G.length;while(tail>0&&G[tail-1]<0)tail--;
  row=G.subarray(0,tail);
  if(r>=K-1)pair.push(at(row,h0));
 }
 if(expected){
  check(pair.toString()===expected.toString(),"checkpoint mismatch");
  check(pair[0]<l0&&pair[1]>=l0,"not winning at the specified horizon");
  let shift=0;while(at(row,h0+shift+1)>=l0+shift+1)shift++;
  let inflated=at(row,h0+shift);
  const den=q*D*(3+K),num=p*D*(3+K)-1-shift;
  console.log({D,p,q,goods:K+3,h0,l0,pair,shift,inflated,inspected,valid,bound:num+"/"+den});
 }
 return inspected;
}
let small=0;
for(let D of [2,3,4])for(let q=2;q<=5;q++)for(let p=1;p<q;p++)small+=verify(D,p,q,8,null,true);
console.log({bruteStates:small});
verify(64,9,10,56,[830,836]);
verify(96,25,28,97,[3550,3554]);
verify(112,33,37,109,[5477,5491]);

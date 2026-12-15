/* Exact polynomial-basis field example, GF(128), modulus 0x83. No dependencies. */
(() => {
'use strict';
const q=128, N=8192;
function mul(a,b){let r=0; while(b){if(b&1)r^=a; b>>=1; a<<=1;if(a&q)a^=0x83;}return r;}
function pow(a,e){let r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
function trace(a){let r=0;for(let i=0;i<7;i++){r^=a;a=mul(a,a);}return r;}
function parity(a){let p=0;while(a){p^=1;a&=a-1;}return p;}
const cube=Array.from({length:q},(_,x)=>pow(x,3));const h=Array.from({length:q},(_,x)=>trace(pow(x,9)));
const B=(a,b)=>cube[a]^cube[b]^cube[a^b];
const t0=Array.from({length:N},(_,z)=>parity((z>>7)&(cube[z&127]>>1)));
const t1=t0.map((v,z)=>v^h[z&127]);
const delta=(f,u,v,z)=>f[z]^f[z^u]^f[z^v]^f[z^u^v];
const corr=(f,u,v)=>{let r=0;for(let z=0;z<N;z++)r+=delta(f,u,v,z)?-1:1;return r;};
const singular=[];let balanced;
for(let a=1;a<q;a++)for(let b=a+1;b<q;b++)if((a^b)>b){if(B(a,b)===1)singular.push([a,b]);else if(!balanced)balanced=[a,b];}
let witness;
for(let a=1;a<q&&!witness;a++)for(let b=a+1;b<q;b++)if((a^b)>b&&B(a,b)!==1&&delta(h,a,b,0)){witness=[a,b];break;}
// Six-point pattern with same cube polar, opposite switched polar. Both triples disjoint.
let six=null;const seen=new Map();for(let a=1;a<q&&!six;a++)for(let b=a+1;b<q;b++)if((a^b)>b){const w=B(a,b),p=delta(h,a,b,0),old=seen.get(w);if(old&&old.p!==p){six=[...old.points,a,b,a^b];break;}if(!old)seen.set(w,{p,points:[a,b,a^b]});}
const d1=document.querySelector('#switch-demo');if(d1){const sel=d1.querySelector('select'),output=d1.querySelector('output');function run(){const f=cube.map((v,x)=>v^(sel.value==='switch'?h[x]:sel.value==='bad'?(x===0?1:0):0));let max=0,wa=0,wb=0;for(let a=1;a<q;a++){const counts=new Uint16Array(q);for(let x=0;x<q;x++)counts[f[x]^f[x^a]]++;for(let b=0;b<q;b++)if(counts[b]>max){max=counts[b];wa=a;wb=b;}}output.textContent=`Maximum differential count: ${max}. ${max===2?'APN in this finite field.':'Not APN in this finite field.'} Witness: a=${wa}, b=${wb}.`; }sel.addEventListener('change',run);run();}
const d2=document.querySelector('#correlation-demo');if(d2){const sel=d2.querySelector('select'),output=d2.querySelector('output');function run(){if(sel.value==='six'){const p0=six.reduce((a,x)=>a^t0[x],0),p1=six.reduce((a,x)=>a^t1[x],0);output.textContent=`Six x-points (y=0): ${six.join(', ')}. XOR parity: P₀ = ${p0}; P₁ = ${p1}.`;return;}const [a,b]=sel.value==='singular'?singular[0]:sel.value==='witness'?witness:balanced;output.textContent=`u=(${a},0), v=(${b},0); B(a,b)=${B(a,b)}. Exact signed sums: P₀ = ${corr(t0,a,b)}; P₁ = ${corr(t1,a,b)} (out of ${N} terms each).`; }sel.addEventListener('change',run);run();}
})();

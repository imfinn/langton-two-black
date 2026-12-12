"use strict";
// Optional independent numerical checks. The Lean proofs use no replay data.
const assert = require('node:assert/strict');
const family = require('../docs/square-cubic/stack.js');
const dx = [1,0,-1,0], dy = [0,1,0,-1];

function verify(n,board,x,y,d,ct,mask=-1) {
  let tick=0, last=2, two=2, ww=0, bb=0, initial=0, gain=0;
  ct.fill(0);
  const colors = mask;
  for (;;) {
    const p=n*y+x;
    const b=mask<0?board[p]:(mask>>p)&1;
    if (mask<0) board[p]^=1;
    else mask ^= 1<<p;
    if (tick<2) initial+=1-2*b;
    if (two===b) { if (b===0) ww++; else bb++; }
    two=last; last=b;
    gain+=1-2*b;
    d=(d+(b?1:3))&3;
    tick++;
    const X=x+dx[d], Y=y+dy[d];
    if(X<0||Y<0||X>=n||Y>=n) break;
    if(X!==x) ct[Math.min(x,X)]++;
    x=X;y=Y;
  }
  const err=()=>{throw new Error(JSON.stringify({n,colors,tick,ww,bb,ct}))};
  if (tick>2*n*(ww+bb+1)+1 || ww+bb>2*Math.min(ww,bb)+n*n+2 ||
      tick>2*n*(2*Math.min(ww,bb)+n*n+3)+1) err();
  if (tick>=2 && 2*(ww-bb)!==2*gain-initial-(2-2*two-2*last)) err();
  const a=4*Math.floor(n*n/4)+2;
  let sum=0,outer=0;
  for(let i=0;i<n-1;i++) {
    sum+=ct[i];
    const dist=Math.min(i+1,n-1-i);
    if (dist===1 && ct[i]>2*Math.floor(n*n/4)+2) err();
    if (dist===2 && ct[i]>a) err();
    if (dist<=4) outer+=ct[i];
    if (i>=2 && (ct[i]>a+4*n*ct[i-2] || ct[i-2]>a+4*n*ct[i])) err();
  }
  if (outer>64*n**3 || tick<2*sum || tick>2*sum+2) err();
  return {tick,ww,bb};
}
let total=0;
for(let n=1;n<=4;n++){
  let maxTime=0, maxRarer=0;
  const ct=new Int32Array(n-1);
  for(let m=0;m<1<<(n*n);m++) for(let p=0;p<n*n;p++) for(let d=0;d<4;d++) {
    const {tick,ww,bb}=verify(n,null,p%n,Math.floor(p/n),d,ct,m);
    maxTime=Math.max(tick,maxTime); maxRarer=Math.max(maxRarer,Math.min(ww,bb));total++;
  }
  console.log({n,maxTime,maxRarer});
}
console.log('All small-board starts verified',total);
for (const n of [26,42,82,162,322,422]) {
  const {seed,path,exit}=family(n), ct=new Int32Array(n-1);
  const out=verify(n,seed,path[0]%n,Math.floor(path[0]/n),2,ct);
  assert.equal(out.tick,exit);
  console.log({n,...out});
}

function checkReset(k) {
  const n=k+6, board=new Uint8Array(n*n), paint=(x,y)=>{board[x+n*y]=1};
  for(let y=1;y<=k+2;y++) paint(0,y);
  for(const [x,y] of [[1,0],[1,k+3],[1,k],[2,0],[2,k+1],[3,k+2],[4,k],[4,k+1]]) paint(x,y);
  for(let y=1;y<k;y++) paint(3,y);
  for(let a=0;a<=k/2+1;a++){paint(4+a,a);paint(4+a,k+3-a)}
  const old=board.slice(), ct=new Int32Array(n-1);
  let x=2,y=0,d=0;
  for(let i=0;i<12*k+32;i++){
    const p=x+n*y;
    d=(d+(board[p]?1:3))&3;board[p]^=1;
    const X=x+dx[d];y+=dy[d];
    if(X!==x)ct[Math.min(x,X)]++;
    x=X;
    assert(x>=0&&x<n&&y>=0&&y<n);
  }
  assert.deepEqual([x,y,d],[2,0,0]);
  assert.deepEqual(Array.from(ct.slice(1,4)),[4,4*k+4,4]);
  for(let j=0;j<n;j++) for(let i=2;i<=3;i++) assert.equal(board[i+j*n],old[i+j*n]);
  assert.notDeepEqual(board,old);
}
for(let k=2;k<=250;k+=2)checkReset(k);
console.log('All 125 physical resets verified');

// Read the candidate bitset from Lean and replay it using a flat byte array.
const fs=require("node:fs"), path=require("node:path");
const source=fs.readFileSync(path.join(__dirname,"Langton/PairRecord.lean"),"utf8");
const mask=BigInt(source.match(/example48 : Packed := ⟨(0x[0-9a-f]+)/)[1]);
const seed=Uint8Array.from({length:48**2},(_,i)=>Number(mask>>BigInt(i)&1n));
const run48=verify(48,seed,0,15,0,new Int32Array(47));
assert.deepEqual(run48,{tick:28688,ww:7187,bb:7187});
console.log({n:48,...run48});

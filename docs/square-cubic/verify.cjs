// Run with node verify.cjs. Independently continue on the plane beyond exit.
const stack = require('./stack.js');
const assert = require('node:assert/strict');
const standard = '11010000101111000010010000111101000010000111101000010110011110011000011001011011010110000110110000110000';
for (const N of [...Array.from({length:97},(_,i)=>26+i),222,422]) {
  const {k,w,seed,path,onset,exit,facing} = stack(N);
  const board=seed.slice();
  for (let t=0; t<onset; t++) board[path[t]]^=1;
  assert.equal(board[path[onset-1]],1);
  const ink=new Set();
  board.forEach((v,i)=>{ if (v) ink.add([i%N,Math.floor(i/N)].join()); });
  assert.equal(path[0],7+w+3*N);
  let x=7,y=10*k+3,dx=-1,dy=0;
  for (let j=0; j<104*8; j++) {
    if (j%104===0) assert.deepEqual([x,y,dx,dy],[7-2*j/104,10*k+3+2*j/104,-1,0]);
    if (j===72) assert.deepEqual([x,y],[-1,10*k+5]);
    if (j<72) assert.equal(path[onset+j],x+N*y);
    const key=[x,y].join(), b=ink.has(key);
    assert.equal(+b,Number(standard[(80+j)%104]));
    if (b) { ink.delete(key); [dx,dy]=[-dy,dx]; }
    else { ink.add(key); [dx,dy]=[dy,-dx]; }
    x+=dx; y+=dy;
  }
  assert.equal(facing[exit],2);
  assert.ok(10*onset >= (N-25)**3);
  if ([26,46,62,122,422].includes(N)) console.log({N,onset,exit});
}

// Check both the exact illustrated circuit and the two possible starting axes.
const turns=require('./turns.js')();
assert.deepEqual(turns.map(p=>[p.x,p.y,p.dir]),[
  [0,0,0],[0,1,1],[1,1,0],[1,0,3],[0,0,2],[0,1,1]
]);
assert.deepEqual(turns.map(p=>p.origin),[true,false,false,false,false,true]);
assert.equal(turns.map(p=>p.dir<2?"+":"-").join(""),"+++--+");
for (const axis of [0,1]) {
  // For each requested sign, the incoming axis determines a unique heading.
  const headings=Array.from("+++---",(u,i)=>(axis+i)%2 + (u==="+"?0:2));
  const left=(a,b)=>(a+1)%4===b;
  assert.equal(left(headings[0],headings[1]),left(headings[4],headings[5]));
  let x=0,y=0;
  for (const dir of headings.slice(1,5)) {
    x+=[1,0,-1,0][dir]; y+=[0,1,0,-1][dir];
  }
  assert.equal(x,0); assert.equal(y,0);
}
console.log("Diagonal circuit and forbidden first return match.");

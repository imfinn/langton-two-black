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

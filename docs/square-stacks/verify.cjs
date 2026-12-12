"use strict";
// Replay all slider settings with a direct Cartesian step, independent of the
// path/facing arrays driving the canvas. Also test the larger side 415.
const assert = require("node:assert/strict");
const {stack,prepare,ten,twelve} = require("./model.js");
let total=0;

function verify(N,withPath) {
  const {n,layers,start,width,cost,link,seed,exit,landing,path,facing,visits}=
    withPath ? stack(N) : prepare(N);
  assert.equal(width,4*n+8);
  assert.ok(width+5<=N && 8*layers-1<=N);
  assert.ok(5*(N-8)**3<=16*exit && 16*exit<=5*N**3);
  const board=seed.slice(), arrivals=new Uint32Array(seed.length);
  let x=width+2,y=8*(layers-1)+5,dx=-1,dy=0,t=0;
  while(x>=0 && x<N && y>=0 && y<N) {
    assert.ok(t<exit);
    const i=x+N*y, k=Math.floor(t/(cost+link));
    const dir=dx===1?0:dy===1?1:dx===-1?2:3;
    arrivals[i]++;
    if(withPath) {
      assert.equal(path[t],i);
      assert.equal(facing[t],dir);
    }
    if(t%(cost+link)===0) assert.deepEqual({x,y,dir},start[k]);
    if(t%(cost+link)===cost) {
      assert.equal(dy,-1);
      assert.equal(y,8*(layers-1-k)-1);
      for (let j=0;j<width/2;j++) {
        const col=k%2?width+1-j:3+j;
        assert.equal(board[col+N*(y+1)],1-k%2);
      }
    }
    if (board[i]) [dx,dy]=[-dy,dx];
    else [dx,dy]=[dy,-dx];
    board[i]^=1;
    x+=dx; y+=dy; t++;
  }
  assert.equal(t,exit);
  assert.equal(y,-1);
  assert.equal(dy,-1);
  assert.equal(x,width/2+(layers%2?3:1));
  if(withPath) {
    assert.deepEqual(landing,{x,y,dir:3});
    assert.deepEqual(arrivals,visits);
  }
  if(N===39) assert.equal(t,12579);
  if(N===415) assert.equal(t,21657583);
  total+=t;
}

for (let N=26;N<=127;N++) verify(N,true);
verify(415,false);
for (const [sample,xpy,xmy,p,m,end] of [
  [ten(),10,-1,101,104,{x:-1,y:9,dir:2}],
  [twelve(),13,0,85,155,{x:11,y:12,dir:1}]
]) {
  const {side,plus,minus,visits,exit,landing}=sample;
  assert.equal(plus[xpy],p);
  assert.equal(minus[xmy+side-1],m);
  assert.equal(Math.max(...plus),p);
  assert.equal(Math.max(...minus),m);
  for(const counts of [plus,minus,visits]) assert.equal(counts.reduce((x,y)=>x+y),exit-1);
  assert.deepEqual(landing,end);
}
console.log("Passed 102 slider sizes, side 415 and both diagonal counts for both small boards.");
console.log(total+" moves in the reflected stacks.");

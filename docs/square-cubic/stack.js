/* The square family in Langton.SquareStack. Coordinates increase northwards. */
"use strict";
function squareStack(N) {
  const n = Math.floor((N-22)/4), k = Math.floor((N-13)/10);
  const w = 4*n+6, layers = 2*k+1, cost = 8*n*n+52*n+64;
  const onset = cost*layers+20*k, exit = onset+72;
  const seed = new Uint8Array(N*N);
  function paint(x,y) { seed[y*N+x] = 1; }
  const masks = [...Array(n+1).fill([23,9]).flat(),17,7,11,...Array(n).fill([13,21]).flat(),22];
  for (let i=0; i<layers; i++) {
    for (let x=0; x<w; x++) for (let y=0; y<5; y++) {
      if (masks[x] & (1<<y)) paint(8+(i%2 ? w-1-x : x),5*i+(i%2 ? 4-y : y));
    }
    if (i===layers-1) break;
    if (i%2===0) { paint(7,5*i+4); paint(7,5*i+5); }
    else {
      paint(w+8,5*i+1); paint(w+8,5*i+8);
      for (let j=1; j<=6; j++) paint(w+9,5*i+1+j);
    }
  }
  for (const [x,y] of [[-6,1],[-5,1],[-5,2],[-4,1],[-4,3],[-3,0],[-3,3],
                        [-2,0],[-2,2],[-1,2],[0,1],[0,2],[0,3]]) paint(7+x,10*k+3+y);
  const dx = [1,0,-1,0], dy = [0,1,0,-1];
  const board=seed.slice(), path=new Int32Array(exit), facing=new Uint8Array(exit+1);
  const visits=new Uint32Array(N*N);
  let x=w+7, y=3, dir=2;
  for (let t=0; t<exit; t++) {
    if (x<0 || y<0 || x>=N || y>=N) throw Error('Early exit at '+t);
    const index=x+N*y;
    path[t]=index;
    facing[t]=dir;
    visits[index]++;
    if (t===onset && (x!==7 || y!==10*k+3 || dir!==2)) throw Error('Bad launch');
    dir=(dir+(board[index] ? 1 : 3))%4;
    board[index]^=1;
    x+=dx[dir]; y+=dy[dir];
  }
  if (x!==-1 || y!==10*k+5 || dir!==2) throw Error('Bad exit');
  facing[exit]=dir;
  return {N,n,k,w,layers,cost,onset,exit,seed,path,visits,facing};
}
if (typeof module!=='undefined') module.exports=squareStack;

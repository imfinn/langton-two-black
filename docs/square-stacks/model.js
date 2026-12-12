/* Ordinary Langton dynamics on the reflected stack in Langton.Packed.
   The model also works in Node for the figure generator and replay tests. */
"use strict";

const stackLab = (() => {
  const E=0, N=1, W=2, S=3;
  const dx=[1,0,-1,0], dy=[0,1,0,-1];
  const palette = ["#222942","#424378","#6255a7","#9074e2","#b39af9",
                   "#c9b9ff","#96dfdc","#99e4b2","#bef189","#ecff9d"];

  function parameters(side) {
    if (!Number.isInteger(side) || side < 26) throw Error("Expected side ≥ 26");
    const n = Math.floor((side-13)/4), layers = Math.floor((side+1)/8);
    const cost = 40*n*n+160*n+83, link = 4*n+17;
    return {side, n, layers, width:4*n+8, cost, link, exit:layers*cost+(layers-1)*link};
  }

  function prepare(side) {
    const spec = parameters(side);
    const {width, n, layers} = spec;
    const seed = new Uint8Array(side*side);
    const masks = [67,61, ...Array(n).fill([66,60]).flat(), 78,30,63,
                   ...Array(n).fill([38,84]).flat(), 56,81,81];
    const start = [];
    for (let strip=0; strip<layers; strip++) {
      const reversed = strip % 2;
      const base = 8*(layers-1-strip);
      const col = x => reversed ? width+1-x : 3+x;
      const index = (x,y) => col(x) + side*(base+y);
      start.push({x:col(width-1),y:base+5,dir:reversed?E:W});
      for (let x=0; x<width; x++) for (let y=0; y<7; y++) {
        seed[index(x,y)] = ((masks[x] >> y) & 1) ^ reversed;
      }
      if (strip===layers-1) break;
      let x=width/2, y=-1, d=S;
      const connector = [...Array(n+2).fill([W,N,W,S]).flat(), W,N,W,S,W,S,E,S,E];
      for (const next of connector) {
        // Inside the tile the ant uses the row left by the previous sweep.
        // On fresh sites the initial ink supplies the needed turn.
        if (x<0 || y<0) seed[index(x,y)] = Number(next===(d+1)%4) ^ reversed;
        d=next; x+=dx[d]; y+=dy[d];
      }
    }
    return {...spec,seed,start};
  }

  function run(side, seed, pose, exit) {
    const board = seed.slice(), path = new Int32Array(exit), facing = new Uint8Array(exit+1);
    const visits = new Uint32Array(board.length);
    let {x,y,dir} = pose, peak=0;
    for (let t=0; t<exit; t++) {
      if (x<0 || y<0 || x>=side || y>=side) throw Error("Early exit at "+t);
      const i=x+side*y;
      path[t]=i;
      facing[t]=dir;
      peak = Math.max(peak,++visits[i]);
      dir = (dir+(board[i] ? 1 : 3))%4;
      board[i]^=1;
      x+=dx[dir]; y+=dy[dir];
    }
    if (x>=0 && y>=0 && x<side && y<side) throw Error("Still inside at "+exit);
    facing[exit]=dir;
    return {path,facing,visits,peak,landing:{x,y,dir}};
  }

  function stack(side) {
    const m = prepare(side);
    return {...m,...run(side,m.seed,m.start[0],m.exit)};
  }

  function heat(count,peak) {
    if (count===0) return palette[0];
    return palette[1+Math.round(8*Math.sqrt((count-1)/Math.max(1,peak-1)))];
  }

  // The two boards in Langton.DiagonalTen. Row zero is the bottom edge.
  function sample(rows,yStart,exit) {
    const side=rows.length, seed=Uint8Array.from(rows.join(""), Number);
    const {path,landing}=run(side,seed,{x:0,y:yStart,dir:E},exit);
    const visits=new Uint16Array(side*side);
    const plus=new Uint16Array(2*side-1), minus=new Uint16Array(2*side-1);
    // The diagonal theorem counts the moves preceding the exit move.
    for (let t=0; t<path.length-1; t++) {
      const x=path[t]%side, y=Math.floor(path[t]/side);
      visits[path[t]]++; plus[x+y]++; minus[x-y+side-1]++;
    }
    return {side,exit,seed,visits,plus,minus,landing};
  }
  function ten() {
    return sample([
      "0010011110","0000000111","1101001110","1001001100","1011001010",
      "0000100100","0001101100","0110111010","1101100101","0011010010"
    ],8,594);
  }
  function twelve() {
    return sample([
      "000001000110","100101111100","000110100011","101011100101",
      "100000110010","011001011010","010011100010","010101010100",
      "000000000111","010010110111","100000111111","000001000010"
    ],2,899);
  }
  return {stack,parameters,prepare,run,heat,ten,twelve};
})();
if (typeof module!=="undefined") module.exports=stackLab;

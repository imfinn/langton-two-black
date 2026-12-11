/* Run with "node verify.cjs" in this folder. Pass --write to regenerate the two SVGs. */
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const simulate = require("./replay.js");

function verify(N) {
  const {n, positions, returns, time} = simulate(N);
  // Independent construction in the unrotated coordinate system.
  const k = n+4, m = 2*k;
  const north = [10,6,17,9,...Array(n).fill([23,9]).flat(),22,12,22,8];
  const south = [10,9,26,25,...Array(n).fill([26,25]).flat(),8,1,15,6];
  const cells = new Set(["0,0","0,1"]);
  const key = (x,y) => x + "," + y;
  for (let i=0;i<m;i++) for (let j=0;j<5;j++) {
    if ((north[i]>>j)&1) cells.add(key(j-2,i+2));
    if ((south[i]>>j)&1) cells.add(key(2-j,-i-1));
  }
  assert.equal(cells.size, 12*k-11);
  let x=0, y=0, dx=0, dy=1;
  for (let t=0; t<=time; t++) {
    const head = positions[t];
    assert.equal(head.x, m+1-y);
    assert.equal(head.y, 2+x);
    assert.equal([1,0,-1,0][head.dir], 0-dy);
    assert.equal([0,1,0,-1][head.dir], 0+dx);
    if (t === time) break;
    const p = key(x,y);
    assert.equal(head.black,cells.has(p));
    if (cells.has(p)) { cells.delete(p); [dx,dy]=[-dy,dx]; }
    else { cells.add(p); [dx,dy]=[dy,-dx]; }
    x+=dx; y+=dy;
  }
  assert.equal(returns[k],8*k*k+52*k-40);
  assert.equal(time,8*k*k+56*k-39);
  assert.equal(time, (4*k+2)**2/2 + 12*(4*k+2)-65);
}

function picture(file, label, elements) {
  const svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 372" role="img">' +
    '<title>'+label+'</title><g font-family="Inter, sans-serif" font-size="16">' +
    elements.join("\n") + '</g></svg>\n';
  const out = path.join(__dirname,file);
  if (process.argv.includes("--write")) fs.writeFileSync(out,svg);
  assert.equal(fs.readFileSync(out,"utf8"),svg);
}

function plot() {
  const {time,positions,returns,crossings} = simulate(42);
  const label = (x,y,t,c,anchor="start") => '<text x="'+x+'" y="'+y+
    '" fill="'+c+'" text-anchor="'+anchor+'">'+t+'</text>';
  const line = (x,y,X,Y,c,dashed="none") => '<path d="M'+x+' '+y+'L'+X+' '+Y+
    '" stroke="'+c+'" stroke-dasharray="'+dashed+'"/>';
  const hx = t => Math.round(60+548*t/time);
  const hy = x => 302-6*x;
  const fg = "#c9cce4";
  const a = [label(60,28,"Column",fg)];
  for(const x of [0,10,20,30,41]) {
    a.push(line(60,hy(x),608,hy(x),"#383e5c"),label(44,hy(x)+6,x,fg,"end"));
  }
  for(const t of [0,320,640,960,time]) {
    a.push(line(hx(t),56,hx(t),302,"#454965","3 5"),label(hx(t),330,t,fg,"middle"));
  }
  a.push(label(334,359,"Moves",fg,"middle"));
  for(let i=1;i<returns.length;i++) {
    if (i%2 === 1) a.push('<rect fill="#8079da" opacity=".09" x="'+
      hx(returns[i-1])+'" y="56" width="'+(hx(returns[i])-hx(returns[i-1]))+'" height="246"/>');
  }
  function point(i) { return hx(i)+" "+hy(positions[i].x); }
  let d="M"+point(0);
  for(let i=1;i<=time;i++) d+="L"+point(i);
  a.push('<path d="'+d+'" fill="none" stroke="#b3a0fa" stroke-width="2.6" stroke-linejoin="round"/>');
  for(const t of returns) a.push('<circle cx="'+hx(t)+'" cy="'+hy(21)+'" r="4.6" fill="#dcf98c" stroke="#10162d" stroke-width="1.3"/>');
  a.push('<circle cx="608" cy="'+hy(3)+'" r="5" fill="#ff946b"/>');
  picture("circuits.svg","The ant’s column over all 1,321 moves on a five-row board of width 42",a);

  const b=[label(62,28,"Crossings","#31334e")];
  for(const j of [0,60,120,180,240]) {
    b.push(line(60,305-j,612,305-j,"#d7d7e6"),label(49,310-j,j,"#55596f","end"));
  }
  for(let i=1;i<42;i++) {
    const x = 64+13.35*(i-1), cap=12*Math.min(i,42-i)+2;
    b.push('<rect x="'+x+'" y="'+(305-cap)+'" width="10.5" height="'+cap+'" rx="2" fill="#c7baf5"/>');
    b.push('<rect x="'+x+'" y="'+(305-crossings[i])+'" width="10.5" height="'+crossings[i]+'" fill="#3c238d"/>');
    if([1,11,21,31,41].includes(i)) b.push(label(x+5,329,i,"#55596f","middle"));
  }
  b.push(label(338,358,"Seam index","#55596f","middle"));
  picture("seams.svg","The 41 seam crossing counts of the 42-column witness compared to the universal bounds",b);
}
for(let width=18; width<=74; width++) verify(width);
plot();
console.log("All 57 board widths match an independent rotated replay. Both figures match.");

"use strict";
const fs=require("node:fs");
const path=require("node:path");
const {stack,heat}=require("./model.js");

// Draw the same 39×39 replay used on first load. Group cells into one SVG path per color.
const m=stack(39), cells = new Map();
const X=x=>43+13*x, Y=y=>21+13*(38-y);
const point=i=>[X(i%39),Y(Math.floor(i/39))].join(",");
for (let i=0; i<m.visits.length; i++) {
  const color=heat(m.visits[i],m.peak);
  const x=X(i%39)-5.5, y=Y(Math.floor(i/39))-5.5;
  cells.set(color,(cells.get(color)||"")+"M"+x+" "+y+"h11v11h-11z");
}
const out=[
  '<svg xmlns="http://www.w3.org/2000/svg" width="580" height="550" viewBox="0 0 580 550" role="img" aria-labelledby="title desc">',
  '<title id="title">Five reflected strips on a square of side 39</title>',
  '<desc id="desc">A heat map of all 12,579 reads. The ant starts at the top right. Four orange paths link alternating rows of heavily visited squares. The last step leaves through the bottom.</desc>',
  '<rect width="580" height="550" fill="#14192e"/>'
];
for (const [color,d] of cells) out.push('<path fill="'+color+'" d="'+d+'"/>');
const links=[];
for(let i=0; i<m.layers-1; i++) {
  const t=(m.cost+m.link)*i+m.cost;
  links.push("M"+Array.from(m.path.slice(t,t+m.link+1),point).join("L"));
}
links.push("M"+point(m.path[m.exit-1])+"V534");
for(const [stroke,width] of [["#14192e",8],["#ff9b71",4]]) {
  out.push('<path fill="none" stroke="'+stroke+'" stroke-width="'+width+'" d="'+links.join("")+'" stroke-linecap="round" stroke-linejoin="round"/>');
}
out.push('<g stroke="#14192e" stroke-width="2.5" stroke-linejoin="round">',
  '<path fill="#ff9b71" transform="translate('+point(m.path[0])+')" d="M-14 0L10-11L6 0L10 11Z"/>',
  '<path fill="#ff9b71" transform="translate('+X(m.landing.x)+' 533)" d="M0 13L-9-6L0-3L9-6Z"/>',
  '</g></svg>');
fs.writeFileSync(path.join(__dirname,"packed.svg"),out.join("\n")+"\n");

"use strict";

// Start with a single black cell at the origin and an eastbound arrival.
// This short example illustrates the first-return test in DiagonalWord.lean.
function turnSequence() {
  let x=0, y=0, dir=0;
  const ink=new Set(["0,0"]), arrivals=[];
  for (let i=0;i<6;i++) {
    const key=x+","+y, black=ink.has(key);
    arrivals.push({x,y,dir,black,origin:ink.has("0,0")});
    dir=(dir+(black?1:3))%4;
    if (black) ink.delete(key); else ink.add(key);
    x+=[1,0,-1,0][dir];
    y+=[0,1,0,-1][dir];
  }
  return arrivals;
}

if (typeof module !== "undefined" && module.exports) module.exports=turnSequence;
if (typeof document !== "undefined") {
  const get=id=>document.getElementById(id);
  const dial=get("turn-index"), steps=turnSequence();
  const notes=[
    "Enter the black cell from the west. East increases x + y, so the first sign is positive.",
    "Black turns the ant left toward the north. The original cell has flipped to white.",
    "The next cell was white, so the ant turns right toward the east. That makes three positive signs.",
    "A right turn toward the south decreases x + y. This is the first negative sign.",
    "Heading west, the ant returns to its first cell. The paint here is now white.",
    "White forces a right turn from west to north. The sixth sign is positive. The original cell flips back to black."
  ];
  const point=p=>(160+p.x*98)+" "+(161-p.y*98);
  function draw() {
    const n=+dial.value, now=steps[n-1];
    get("turn-ant").setAttribute("transform","translate("+point(now)+") rotate("+(-90*now.dir)+")");
    get("turn-cell").setAttribute("fill",now.origin?"#0b0e17":"#fff");
    get("turn-color").textContent=now.origin?"Black":"White";
    get("turn-phase").textContent=n===1?"at start":n===6?"after turn":n===5?"on return":"after flip";
    get("turn-track").setAttribute("d","M62 161L"+steps.slice(0,Math.min(n,5)).map(point).join("L"));
    [...get("turn-arrows").children].forEach((arrow,i)=>arrow.style.display=i<n?"":"none");
    get("turn-choice").style.display=n===6?"":"none";
    [...get("sign-strip").children].forEach((el,i)=>{
      el.classList.toggle("future",i>=n);
      el.classList.toggle("current",i===n-1);
    });
    get("turn-number").textContent=n+" of 6";
    dial.setAttribute("aria-valuetext",n+" of 6, heading "+["east","north","west","south"][now.dir]);
    get("turn-note").textContent=notes[n-1];
  }
  dial.oninput=draw;
  get("turn-progress").hidden=false;
  draw();
}

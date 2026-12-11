// The phase of standardWord in positive_speed/Langton/MarkersWord.lean.
// Run "node docs/markers/explorer.js" to verify the census and refresh markers.svg.
(() => {
  "use strict";
  const highway = "11010000101111000010010000111101000010000111101000010110011110011000011001011011010110000110110000110000";
  const example = "1001010110";
  const onHighway = word => (highway + highway).includes(word);
  const words = n => Array.from({length: 2**n}, (_,i) => i.toString(2).padStart(n,"0"));

  // Prescribe each first read, then enforce alternation on return visits.
  function trace(word) {
    const reads = new Map(), points = [[0,0]];
    const delta = [[0,1],[1,0],[0,-1],[-1,0]];
    let dir = 0;
    for (let i = 0; i < word.length; i++) {
      const [x,y] = points[i], key = x + "," + y;
      const previous = reads.get(key);
      if (previous !== undefined && word[previous] === word[i]) {
        return {points, conflict: [previous,i]};
      }
      reads.set(key,i);
      dir = (dir + (word[i] === "0" ? 1 : 3)) % 4;
      points.push([x+delta[dir][0], y+delta[dir][1]]);
    }
    return {points, conflict: null};
  }
  const physical = word => !trace(word).conflict;
  const dictionary = [];
  for (let n = 1; n <= 10; n++) {
    dictionary.push(...words(n).filter(w => !onHighway(w) && onHighway(w.slice(1)) &&
      onHighway(w.slice(0,-1)) && physical(w)));
  }
  const possible = words(10).filter(physical);
  function witness(marker) {
    const examples = possible.filter(w => w.includes(marker));
    const score = w => {
      const isolated = dictionary.every(m => m === marker || !w.includes(m));
      const distinct = new Set(trace(w).points.map(String)).size;
      return (isolated ? 100 : 0) + 10 * distinct -
        Math.abs(w.indexOf(marker) - (10-marker.length)/2);
    };
    return examples.sort((a,b) => score(b)-score(a))[0];
  }

  function analyze(word, selected) {
    const {points,conflict} = trace(word);
    const marker = conflict ? null : selected || dictionary.find(m => word.includes(m));
    const at = marker ? word.indexOf(marker) : -1;
    const inMarker = i => !!marker && i >= at && i < at+marker.length;
    let label, detail;
    if (conflict) {
      label = "Impossible read";
      detail = "Turns " + (conflict[0]+1) + " and " + (conflict[1]+1) +
        " ask for the same color on consecutive visits to one square. The first visit flips it.";
    } else if (marker) {
      label = "Defect";
      detail = "Turns " + (at+1) + "–" + (at+marker.length) + " spell " + marker +
        ". No starting phase of the standard highway contains this marker.";
    } else {
      const phases = [...highway].map((_,i) => i).filter(i => (highway + highway).startsWith(word,i));
      label = "Highway match";
      detail = "The ten turns occur on the standard highway at " +
        (phases.length === 1 ? "phase " : "phases ") + phases.join(", ") + ", counting from phase 0.";
    }
    const bad = i => conflict && conflict.includes(i);
    const tone = i => bad(i) ? "bad" : inMarker(i) ? "hit" : "";
    return {word, points, label, detail, tone, conflict};
  }

  function picture({word,points,tone,conflict,label}) {
    const X = points.map(p => p[0]), Y = points.map(p => p[1]);
    const span = a => Math.max(...a)-Math.min(...a);
    const center = a => (Math.max(...a)+Math.min(...a))/2;
    const step = Math.min(78, 490/span(X), 260/span(Y));
    const xy = ([x,y]) => [320 + (x-center(X))*step, 176 - (y-center(Y))*step];
    const [gx,gy] = xy([0,0]);
    const ink = "#151930", white = "#f7f6ff", violet = "#b99aff", lime = "#dcf98c", peach = "#ffb682";
    const text = (x,y,s,color,size=20) => '<text x="' + x + '" y="' + y + '" fill="' + color +
      '" font-family="ui-monospace,monospace" text-anchor="middle" font-size="' + size + '" font-weight="700">' + s + '</text>';
    let svg = '<svg xmlns="http://www.w3.org/2000/svg" width="640" height="450" viewBox="0 0 640 450" role="img" aria-label="' +
      word + '. ' + label + '."><title>Ten turns ' + word + '</title><defs>' +
      '<pattern id="lattice" patternUnits="userSpaceOnUse" x="' + (gx-step/2) + '" y="' + (gy-step/2) +
      '" width="' + step + '" height="' + step + '"><path d="M0 ' + step + 'V0H' + step +
      '" stroke="#3d446a" stroke-width="1.75" fill="none"/></pattern></defs>' +
      '<rect width="640" height="450" fill="' + ink + '"/><rect width="640" height="350" fill="url(#lattice)"/>';
    const dot = (x,y,r,fill,edge) => '<circle cx="' + x + '" cy="' + y + '" r="' + r + '" fill="' +
      fill + '" stroke="' + edge + '" stroke-width="3"/>';
    const arrows = [];
    for (let i = 0; i < points.length-1; i++) {
      const [x,y] = xy(points[i]), [u,v] = xy(points[i+1]);
      const color = tone(i) === "hit" ? lime : violet;
      const angle = Math.atan2(v-y,u-x)*180/Math.PI;
      svg += '<path d="M' + x + ' ' + y + 'L' + u + ' ' + v +
        '" fill="none" stroke="' + color + '" stroke-width="6" stroke-linecap="round"/>';
      arrows.push('<path d="M-4 -7 L5 0 L-4 7" stroke="' + color + '" stroke-width="4" fill="none" ' +
        'transform="translate(' + (x+u)/2 + ' ' + (y+v)/2 + ') rotate(' + angle + ')"/>');
    }
    svg += arrows.join("");
    const seen = new Set();
    for (let i = 0; i < points.length-1; i++) {
      const key = String(points[i]);
      if (seen.has(key)) continue;
      seen.add(key);
      const [x,y] = xy(points[i]);
      const color = tone(i) === "hit" ? lime : violet;
      svg += dot(x,y,Math.min(12,step*.20),word[i] === "1" ? ink : white, color);
    }
    const [sx,sy] = xy(points[0]), [ex,ey] = xy(points[points.length-1]);
    svg += '<path d="M' + (sx-11) + ' ' + (sy-21) + 'l11 -14 11 14z" fill="' + white + '"/>';
    if (conflict) {
      svg += '<path d="M-13 -13L13 13M-13 13L13 -13" transform="translate(' + ex + ' ' + ey +
        ')" stroke="' + peach + '" stroke-width="6" stroke-linecap="round"/>';
    } else {
      svg += dot(ex,ey,6,"#70e4ea",ink);
    }
    svg += '<path d="M0 350H640" stroke="#444967"/>';
    for (let i=0; i<10; i++) {
      const color = tone(i) === "bad" ? peach : tone(i) === "hit" ? lime : violet;
      const x = 24+60*i;
      svg += '<rect x="' + x + '" y="375" rx="7" width="52" height="52" fill="' +
        (tone(i) ? color : "#252b47") + '"/>' + text(x+26,410,word[i],tone(i) ? ink : white,26);
    }
    return svg + "</svg>";
  }

  if (typeof document === "undefined") {
    const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
    const lean = file => fs.readFileSync(path.join(__dirname,"../../positive_speed/Langton",file),"utf8");
    assert.equal(highway, lean("MarkersWord.lean").match(/bits "([01]+)"/)[1]);
    assert.deepEqual(dictionary,[...lean("MarkersCensus.lean").matchAll(/bits "([01]+)"/g)].map(m => m[1]));
    assert.equal(possible.length,448);
    assert.equal(possible.filter(onHighway).length,84);
    for (const w of possible) assert.equal(!onHighway(w), dictionary.some(m => w.includes(m)));
    for (const m of dictionary) assert.ok(witness(m).includes(m));
    fs.writeFileSync(path.join(__dirname,"markers.svg"),picture(analyze(example))+"\n");
    console.log("All 1,024 words checked. The 36 computed markers agree with the Lean dictionary.");
    console.log(analyze(example).detail);
    return;
  }

  const panel = document.getElementById("tester");
  const bits = panel.querySelector(".bits");
  const buttons = [];
  function update(word, selected) {
    const result = analyze(word,selected);
    panel.querySelector(".marker-image").innerHTML = picture(result);
    panel.querySelector("#classification").textContent = result.label;
    panel.querySelector("#reason").textContent = result.detail;
    buttons.forEach((button,i) => {
      button.textContent = word[i];
      button.className = result.tone(i);
      const turn = word[i] === "1" ? "black, left" : "white, right";
      button.setAttribute("aria-label","Turn " + (i+1) + ", " + turn + ". Flip this turn.");
    });
  }
  for (let i=0; i<10; i++) {
    const b = document.createElement("button");
    b.type = "button";
    b.addEventListener("click", () => {
      const w = buttons.map(button => button.textContent);
      w[i] = w[i] === "1" ? "0" : "1";
      update(w.join(""));
    });
    bits.append(b);
    buttons.push(b);
  }
  for (const b of panel.querySelectorAll("[data-sample]")) {
    b.addEventListener("click", () => update(b.dataset.sample));
  }
  for (const item of document.querySelectorAll(".dictionary code")) {
    const m = item.textContent;
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = m;
    b.setAttribute("aria-label","Show a physical example containing " + m.split("").join(" "));
    b.addEventListener("click", () => {
      update(witness(m),m);
      panel.focus({preventScroll:true});
      panel.scrollIntoView({block:"center"});
    });
    item.replaceWith(b);
  }
  update(example);
  panel.querySelector(".samples").hidden = false;
  panel.querySelector(".instruction").hidden = false;
})();

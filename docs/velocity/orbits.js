// The figures use the ordinary ant on Z², with north as the positive y axis.
// Run "node docs/velocity/orbits.js" to check the examples and refresh all SVGs.
(() => {
  "use strict";
  const seed = [
    [-3,-3], [-3,-2], [-2,-4], [-2,-2], [-2,-1], [-2,0], [-2,1], [-1,-4],
    [-1,-2], [-1,-1], [-1,0], [0,-3], [1,-3], [1,-2], [2,-3]
  ];
  const mint = "#dcf98c", violet = "#bb9aff", aqua = "#70e4ea", peach = "#ffb682";
  const paper = "#f8f7ff", night = "#14192e", dim = "#777eae";
  const round = x => Number(x.toFixed(3));
  const fmt = x => x.toLocaleString("en-US");
  const pair = ([x,y]) => "(" + x + ", " + y + ")";
  const level = ([x,y]) => x + y;
  const radius = ([x,y]) => Math.max(Math.abs(x), Math.abs(y));

  function run(paint, n) {
    const ink = new Set(paint.map(String)), points = [[0,0]];
    const delta = [[0,1], [1,0], [0,-1], [-1,0]];
    let x = 0, y = 0, dir = 0;
    for (let i = 0; i < n; i++) {
      const key = x + "," + y;
      if (ink.delete(key)) dir = (dir + 3) % 4;
      else { ink.add(key); dir = (dir + 1) % 4; }
      x += delta[dir][0];
      y += delta[dir][1];
      points.push([x,y]);
    }
    return points;
  }

  // All strokes and labels are in display units. A lattice walk is stored
  // as one horizontal or vertical unit per step, preserving every detour.
  function plot(name, title, [cx,cy], scale) {
    const X = x => round(320 + (x-cx)*scale);
    const Y = y => round(225 - (y-cy)*scale);
    const step = round(scale * Math.max(1, Math.ceil(9 / scale)));
    let svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 450" width="640" height="450" role="img" aria-label="' + title + '">' +
      '<title>' + title + '</title><defs><pattern id="mesh-' + name + '" patternUnits="userSpaceOnUse" ' +
      'x="' + X(0) + '" y="' + Y(0) + '" width="' + step + '" height="' + step + '">' +
      '<path d="M0 ' + step + 'V0H' + step + '" fill="none" stroke="#444d73" stroke-width="1" opacity=".62"/></pattern></defs>' +
      '<rect width="640" height="450" fill="' + night + '"/><rect width="640" height="450" fill="url(#mesh-' + name + ')"/>';
    function line([x1,y1], [x2,y2], color, width = 2, dash = "") {
      svg += '<path d="M' + X(x1) + ' ' + Y(y1) + ' L' + X(x2) + ' ' + Y(y2) + '" stroke="' + color +
        '" stroke-width="' + width + '" stroke-dasharray="' + (dash || "none") + '"/>';
    }
    function area(vertices, color, opacity) {
      svg += '<polygon fill="' + color + '" opacity="' + opacity + '" points="' +
        vertices.map(([x,y]) => X(x) + "," + Y(y)).join(" ") + '"/>';
    }
    function path(points, color, weight, opacity = 1) {
      let d = "M" + points[0].join(" ");
      for (let i = 1; i < points.length; i++) {
        const dx = points[i][0] - points[i-1][0];
        d += dx ? "h" + dx : "v" + (points[i][1] - points[i-1][1]);
      }
      svg += '<path d="' + d + '" transform="translate(' + X(0) + ' ' + Y(0) + ') scale(' +
        scale + ' -' + scale + ')" fill="none" stroke="' + color + '" opacity="' + opacity +
        '" stroke-width="' + weight/scale + '" stroke-linecap="round" stroke-linejoin="round"/>';
    }
    function dot([x,y], color, r = 7) {
      svg += '<circle cx="' + X(x) + '" cy="' + Y(y) + '" r="' + r + '" fill="' + color +
        '" stroke="' + night + '" stroke-width="2.25"/>';
    }
    function square([x,y], color, size) {
      svg += '<rect x="' + (X(x)-size/2) + '" y="' + (Y(y)-size/2) + '" width="' + size +
        '" height="' + size + '" rx="1.8" stroke="' + night + '" stroke-width="2" fill="' + color + '"/>';
    }
    function label(text, x, y, color, align = "start") {
      svg += '<text x="' + x + '" y="' + y + '" text-anchor="' + align + '" font-family="ui-monospace,monospace" ' +
        'font-size="22" font-weight="600" fill="' + color + '" stroke="' + night +
        '" stroke-width="7" stroke-linejoin="round" paint-order="stroke">' + text + '</text>';
    }
    function strip(lo, hi, sign) {
      const ends = s => [[-160, sign*(s+160)], [160,sign*(s-160)]];
      const [a,b] = ends(lo), [c,d] = ends(hi);
      area([a,b,d,c], violet, .115);
      line(a,b,violet,2);
      line(c,d,violet,2);
      line(...ends((lo+hi)/2), violet, 1.5, "7 7");
    }
    return {line, area, path, dot, square, label, strip, finish: () => svg + "</svg>"};
  }

  function velocity(n) {
    const points = run(seed,n), end = points[n], phase = n % 104;
    const p = plot("velocity", "A 15-cell seed. After " + n + " steps the head is at " + pair(end) + ".",
      [n/104, n/104-1.6], 383/(2*n/104+11));
    p.path(points, violet, 3.1, .87);
    p.line([0,0], end, night, 7);
    p.line([0,0], end, mint, 3.6);
    p.dot([0,0], paper, 7);
    p.dot(end, mint, 9);
    p.label("(0, 0)", 22, 419, paper);
    p.label(pair(end), 615, 42, mint, "end");
    return {svg: p.finish(), reading: {
      n: fmt(n), phase: Math.floor(n/104) + " periods + " + phase + " moves",
      mean: pair(end.map(v => (v/n).toFixed(5))),
      residual: pair(end.map(v => 104*v - 2*n))
    }};
  }

  let blankPath;
  const blank = () => blankPath || (blankPath = run([], 14000));
  function annuli(r,d) {
    const points = blank(), outer = r+d, scale = 188 / outer;
    const first = R => points.findIndex(point => radius(point) >= R);
    const a = first(r), b = first(outer);
    if (a < 0 || b < 0) throw Error("Extend the blank replay for these radii.");
    const p = plot("annuli", "The blank ant reaches radii " + r + " and " + outer + " at steps " + a + " and " + b + ".", [0,0], scale);
    const box = t => [[-t,-t], [-t,t], [t,t], [t,-t]];
    for (const [t,color] of [[outer,mint],[r,peach]]) {
      const vertices = box(t);
      p.area(vertices, t === r ? night : mint, t === r ? .69 : .07);
      vertices.forEach((v,i) => p.line(v,vertices[(i+1)%4],color,2.4));
    }
    p.path(points.slice(0,a+1), dim, 2.7);
    p.path(points.slice(a,b+1), aqua, 2.8, .92);
    p.dot([0,0], paper, 5.5);
    p.dot(points[a], peach, 8);
    p.dot(points[b], mint, 8);
    p.label("r = " + r, 18, 229, peach);
    p.label("r + d", 621, 211, mint, "end");
    p.label("= " + outer, 621, 239, mint, "end");
    return {svg: p.finish(), reading: {
      r, d, a: fmt(a), b: fmt(b), elapsed: fmt(b-a), ratio: ((b-a)/d).toFixed(1)
    }};
  }

  function delayed(j) {
    const marker = [2*j+2,2*j], boundary = 104*j, outgoing = boundary+623;
    const points = run([...seed,marker], outgoing + 104*Math.max(j,8));
    const xs = points.map(p => p[0]), ys = points.map(p => p[1]);
    const center = a => (Math.min(...a) + Math.max(...a)) / 2;
    const scale = 378 / (Math.max(...ys) - Math.min(...ys));
    const p = plot("delayed", "One extra black square at " + pair(marker) + " redirects the ant from northeast to northwest.",
      [center(xs),center(ys)], scale);
    p.strip(-7,4*j+11,1);
    const thick = Math.min(3.5, scale*.55);
    p.path(points.slice(0,boundary+1), mint, thick);
    p.path(points.slice(boundary,outgoing+1), peach, thick);
    p.path(points.slice(outgoing), aqua, thick);
    p.dot(points[0],paper);
    p.dot(points[points.length-1],aqua);
    p.square(marker,peach,15);
    p.label("x + y = " + (4*j+11), 615, 39, violet, "end");
    p.label("x + y = −7", 23, 425, violet);
    return {svg: p.finish(), reading: {
      j, width: 2*j+9, diameter: 2*j+5, marker: pair(marker), peak: 4*j+11, time: fmt(boundary+545)
    }};
  }

  function diameterZero() {
    const points = blank().slice(0, 10095+104*10+1);
    const p = plot("blank", "The blank ant fits between x − y = −34 and 48, with a southwest translating tail.", [0,-5], 5.7);
    p.strip(-34,48,-1);
    p.path(points.slice(0,10096), violet, 1.85, .85);
    p.path(points.slice(10095), mint, 2.35);
    p.dot(points[0],paper,6);
    p.dot(points[9922],peach,8);
    p.dot(points[8918],peach,8);
    p.label("−34", 181, 74, peach, "end");
    p.label("48", 499, 322, peach);
    p.label("x − y = 7", 615, 43, violet, "end");
    return p.finish();
  }

  if (typeof document === "undefined") {
    const assert = require("node:assert/strict");
    const fs = require("node:fs"), path = require("node:path");
    const write = (file, svg) => fs.writeFileSync(path.join(__dirname,file), svg + "\n");
    const highway = run(seed,104*24);
    for (let n = 104; n < highway.length; n++) {
      assert.deepEqual(highway[n], highway[n-104].map(v => v+2));
    }
    for (let j = 2; j <= 36; j++) {
      const t = 104*j+623;
      const points = run([...seed,[2*j+2,2*j]],t+104*Math.max(8,j));
      const levels = points.map(level);
      assert.equal(Math.min(...levels), -6);
      assert.equal(Math.max(...levels), 4*j+11);
      assert.equal(levels[54], -6);
      assert.equal(levels[t-78], 4*j+11);
      assert.deepEqual(points[t+104], [points[t][0]-2,points[t][1]+2]);
    }
    const levels = blank().map(([x,y]) => x-y);
    assert.equal(Math.min(...levels), -34);
    assert.equal(Math.max(...levels), 48);
    assert.equal(levels[9922], -34);
    assert.equal(levels[8918], 48);
    for (let r = 3; r <= 18; r++) {
      for (let d = 1; d <= 10; d++) assert.ok(annuli(r,d).reading.ratio >= 1);
    }
    write("drift.svg",velocity(1248).svg);
    write("../annuli/crossing.svg",annuli(10,8).svg);
    write("../strips/turn.svg",delayed(15).svg);
    write("../strips/blank.svg",diameterZero());
    console.log([velocity(1248),annuli(10,8),delayed(15)].map(example => example.reading));
    return;
  }

  const figure = document.querySelector("[data-example]");
  if (!figure) return;
  const draw = {velocity, annuli, delayed}[figure.dataset.example];
  const inputs = Array.from(figure.querySelectorAll('input[type="range"]'));
  const update = () => {
    const {svg,reading} = draw(...inputs.map(i => Number(i.value)));
    figure.querySelector(".orbit-picture").innerHTML = svg;
    for (const field of document.querySelectorAll("[data-read]")) {
      field.textContent = reading[field.dataset.read];
    }
  };
  for (const slider of inputs) slider.addEventListener("input", update);
  update();
  figure.querySelector(".controls").hidden = false;
})();

"use strict";

// dates 0,...,T−1. A frame records the board just before the next move.
function record(T) {
  const frames = [], open = new Map(), pairs = [];
  const directions = [[0,1], [1,0], [0,-1], [-1,0]];
  let x = 0, y = 0, heading = 0;
  for (let t = 0; t <= T; t++) {
    const key = x + "," + y;
    const black = open.has(key);
    frames.push({ x, y, heading, black, sites: new Set(open.keys()) });
    if (t === T) break;
    if (black) {
      pairs.push({ key, write:open.get(key), read:t });
      open.delete(key);
    } else open.set(key, t);
    heading = (heading + (black ? 3 : 1)) % 4;
    x += directions[heading][0];
    y += directions[heading][1];
  }
  return { frames, pairs };
}

function init() {
  const T = 20;
  const { frames } = record(T);
  const counts = frames.slice(0,T).map(f => f.sites.size);
  const byId = id => document.getElementById(id);
  const grid = byId("grid"), time = byId("time"), play = byId("play");
  let timer = null;

  function stop() {
    clearInterval(timer);
    timer = null;
    play.textContent = "Play";
  }

  function draw(t) {
    const frame = frames[t];
    const {x, y, heading, black, sites} = frame;
    const direction = "NESW"[heading];
    const label = [x,y].join(", ").replaceAll("-", "−");
    const read = t === T ? "Recording ends" : black ? "Black · turn left" : "White · turn right";
    let svg = "";
    // A/B are outlined in their lifetime colors. A colored tile is black.
    for (let j = 1; j >= -2; j--) {
      for (let i = -3; i <= 2; i++) {
        const key = i + "," + j;
        const name = key === "0,-1" ? "A" : key === "-2,-1" ? "B" : "";
        const color = name === "A" ? "#dcf98c" : "#c1a4ff";
        const live = sites.has(key);
        const fill = live ? (name ? color : "#171b2f") : "#efeffb";
        const edge = name ? color : "#444d72";
        svg += '<g transform="translate(' + (i+3)*68 + ' ' + (1-j)*67 + ')">' +
          '<rect x="3" y="3" width="62" height="61" rx="6" fill="' + fill +
          '" stroke="' + edge + '" stroke-width="' + (name ? 4 : 1.5) + '"/>';
        if (name) svg += '<text x="11" y="21" fill="#171b2f" font-size="17" font-weight="700">' + name + '</text>';
        svg += '</g>';
      }
    }
    svg += '<path d="M0 -21 17 16 0 10 -17 16Z" transform="translate(' +
      ((x+3)*68 + 34) + ' ' + ((1-y)*67 + 34) + ') rotate(' + heading*90 +
      ')" fill="#ff9163" stroke="#101326" stroke-width="3" stroke-linejoin="round"/>';
    grid.innerHTML = svg;
    grid.setAttribute("aria-label", "Cut " + t + ". Ant at (" + label + ") facing " + direction + ". " + read + ". " + sites.size + " black squares.");
    byId("state-a").textContent = "A · " + (sites.has("0,-1") ? "black" : "white");
    byId("state-b").textContent = "B · " + (sites.has("-2,-1") ? "black" : "white");
    byId("date").textContent = t === T ? "—" : t;
    byId("ink").textContent = sites.size + " black square" + (sites.size === 1 ? "" : "s");
    byId("cut").textContent = "Cut " + t;
    byId("pose").textContent = "(" + label + ") · " + direction;
    byId("read").textContent = read;
    byId("back").disabled = t === 0;
    byId("next").disabled = t === T;
    time.value = t;
    time.setAttribute("aria-valuetext", t + " moves completed. " + read + ". " + sites.size + " black squares.");
    if (t === T) stop();
  }

  function chart() {
    const K = +byId("limit").value;
    const low = counts.filter(n => n <= K).length;
    byId("value").textContent = "K = " + K;
    byId("low").textContent = low + " of " + T + " shallow";
    const Y = n => 222 - 19*n;
    let svg = "";
    for (let n = 0; n <= 10; n += 2) {
      svg += '<path d="M33 ' + Y(n) + 'h400" stroke="var(--line)"/>' +
        '<text x="24" y="' + (Y(n)+5) + '" text-anchor="end" font-size="15" fill="var(--muted)">' + n + '</text>';
    }
    counts.forEach((n,i) => {
      const X = 43 + 20*i, color = n <= K ? "var(--purple)" : "#aeb1c4";
      svg += '<rect x="' + (X-7) + '" y="' + Y(n) + '" width="14" height="' + 19*n +
        '" rx="3" fill="' + color + '"><title>Cut ' + i + ' · ' + n + ' black</title></rect>';
      if (n === 0) svg += '<circle cx="' + X + '" cy="' + Y(0) + '" r="4" fill="' + color + '"/>';
      if (i % 5 === 0 || i === T-1) {
        svg += '<text x="' + X + '" y="248" text-anchor="middle" font-size="15" fill="var(--muted)">' + i + '</text>';
      }
    });
    svg += '<path d="M33 ' + Y(K) + 'h400" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 4"/>';
    byId("bars").innerHTML = svg;
    byId("bars").setAttribute("aria-label","Counts by cut from 0 through 19 are " + counts.join(", ") + ". " + low + " cuts have at most " + K + " black squares.");
    byId("limit").setAttribute("aria-valuetext", "K equals " + K + ". " + low + " shallow cuts.");
  }

  const move = t => { stop(); draw(t); };
  byId("back").onclick = () => move(+time.value - 1);
  byId("next").onclick = () => move(+time.value + 1);
  byId("reset").onclick = () => move(0);
  time.oninput = () => move(+time.value);
  document.querySelectorAll("[data-to]").forEach(btn => { btn.onclick = () => move(+btn.dataset.to); });
  play.onclick = () => {
    if (timer !== null) return stop();
    if (+time.value === T) draw(0);
    play.textContent = "Pause";
    timer = setInterval(() => draw(+time.value + 1), 550);
  };
  document.addEventListener("visibilitychange", () => { if (document.hidden) stop(); });
  byId("limit").oninput = chart;
  draw(+time.value);
  chart();
}
if (typeof document !== "undefined") init();
if (typeof module !== "undefined") module.exports = { record };

/* The same masks and starting pose as Langton.Tile.Arms.seed.
   This is a viewer and cross-check. The proofs do not invoke JavaScript. */
"use strict";

function provedUpper(N) {
  return 2 * Math.floor(N * N / 4) + 454 * (N - 1) + 2;
}

// Subtracting N²/2 before scaling keeps the intermediate products
// within JavaScript's exact integer range even at a million columns.
function endpoints(N) {
  const sq = N * N;
  const low = (18 * N - 193) / 2;
  const high = provedUpper(N) - sq / 2;
  const edge = (delta, round) => (500000 + round(delta * 1000000 / sq)) / 1000000;
  return {
    left: 200 * low / sq,
    span: 200 * (high - low) / sq,
    lower: edge(low, Math.floor).toFixed(6),
    upper: edge(high, Math.ceil).toFixed(6)
  };
}

function makeTrace(N) {
  if (!Number.isInteger(N) || N < 18 || N > 74) throw new RangeError("Width outside replay range");
  const n = Math.floor((N - 18) / 4);
  const width = 4 * n + 18;
  const time = 8 * n * n + 120 * n + 313;
  const lower = Math.ceil((N * N + 18 * N - 193) / 2);
  const upper = Math.min(provedUpper(N), 24 * Math.floor(N * N / 4) + 4 * (N - 1) + 2);
  const pair = (a, b) => Array(n).fill([a, b]).flat();
  const west = [8, 22, 12, 22, 9, ...pair(23, 9), 17, 6, 10];
  const east = [10, 18, ...pair(11, 19), 11, 19, 2, 16, 30, 12];
  const masks = [...west, 4, 4, ...east, ...Array(N - width).fill(0)];
  const center = west.length;
  const positions = [];
  const returns = [0];
  const crossings = Array(N).fill(0);
  const dx = [1, 0, -1, 0], dy = [0, 1, 0, -1];
  let x = center + 1, y = 2, dir = 2;
  for (let t = 0; t <= time; t++) {
    const outside = x < 0 || x >= N || y < 0 || y >= 5;
    if (outside !== (t === time)) throw new Error("Unexpected exit time at width " + N);
    if (t && x === center + 1 && y === 2 && dir === 2 &&
        masks[center] === 4 && masks[center + 1] === 4) returns.push(t);
    const black = !outside && Boolean((masks[x] >> y) & 1);
    positions.push({ x, y, dir, black, masks: masks.slice(), circuits: returns.length - 1 });
    if (outside) break;
    dir = (dir + (black ? 1 : 3)) % 4;
    masks[x] ^= (1 << y);
    if (dx[dir]) crossings[Math.max(x, x + dx[dir])]++;
    x += dx[dir];
    y += dy[dir];
  }
  if (x !== 3 || y !== -1 || dir !== 3 || masks.length !== N ||
      time < lower || time > upper || returns.length !== n + 5 ||
      returns[returns.length - 1] !== time - 4 * n - 17 ||
      crossings.some((v, i) => {
        const depth = Math.min(i, N - i);
        return v > Math.min(12 * depth + 2, depth + 227);
      })) {
    throw new Error("Witness mismatch at width " + N);
  }
  return { n, N, width, time, center, lower, upper, positions, returns, crossings };
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = makeTrace;
  module.exports.endpoints = endpoints;
}
if (typeof document !== "undefined") {
  const el = id => document.getElementById(id);
  const board = el("board"), moves = el("moves"), cols = el("cols"), play = el("play");
  const fmt = value => value.toLocaleString("en-US");
  const headings = ["east", "north", "west", "south"];
  let trace, t = 0, frame = null, lastTime = 0, fraction = 0;

  function draw() {
    const { N, center, width, positions } = trace;
    const head = positions[t];
    const r = board.getBoundingClientRect();
    if (!r.width) return;
    const ratio = Math.max(1, window.devicePixelRatio || 1);
    const cell = r.width / (N + 1);
    const high = cell * 6.6 + 35;
    const W = Math.round(r.width * ratio), H = Math.round(high * ratio);
    if (board.width !== W || board.height !== H) {
      board.width = W;
      board.height = H;
    }
    const g = board.getContext("2d");
    g.setTransform(ratio, 0, 0, ratio, 0, 0);
    g.fillStyle = "#f1f0fa";
    g.fillRect(0, 0, r.width, high);
    const px = x => (x + 1) * cell;
    const py = y => 30 + (4.9 - y) * cell;
    g.font = "bold 12px Inter, sans-serif";
    g.textAlign = "center";
    g.fillStyle = "#51478b";
    g.fillText("West arm", px((center - 1) / 2), 19);
    g.fillText("East arm", px((width + center + 1) / 2), 19);
    g.fillStyle = "#9979e6";
    g.fillRect(px(center) - cell * 0.5, 23, cell * 2, 3);
    const border = Math.max(0.6, Math.min(1.6, cell * 0.045));
    for (let x = 0; x < N; x++) {
      for (let y = 0; y < 5; y++) {
        const black = (head.masks[x] >> y) & 1;
        g.fillStyle = black ? "#222943" : x >= width ? "#e6e2f6" : "#fff";
        g.fillRect(px(x) - cell / 2, py(y) - cell / 2, cell - border, cell - border);
      }
    }
    g.strokeStyle = "#9894b4";
    g.lineWidth = 1;
    g.strokeRect(px(0) - cell / 2, py(4) - cell / 2, N * cell, 5 * cell);
    const recent = Math.max(0, t - 44);
    g.strokeStyle = "#9c5ffe";
    g.lineWidth = Math.max(1.5, cell * 0.14);
    g.lineCap = "round";
    for (let j = recent; j < t; j++) {
      g.beginPath();
      g.globalAlpha = 0.15 + 0.85 * (j + 1 - recent) / (t - recent);
      g.moveTo(px(positions[j].x), py(positions[j].y));
      g.lineTo(px(positions[j+1].x), py(positions[j+1].y));
      g.stroke();
    }
    g.globalAlpha = 1;
    g.save();
    g.translate(px(head.x), py(head.y));
    g.rotate(-head.dir * Math.PI / 2);
    const a = Math.max(4, cell * 0.41);
    g.beginPath();
    g.moveTo(a, 0);
    g.lineTo(-a * 0.76, -a * 0.82);
    g.lineTo(-a * 0.76, a * 0.82);
    g.closePath();
    g.fillStyle = "#dcf98c";
    g.fill();
    g.strokeStyle = "#182039";
    g.lineWidth = Math.max(1, cell * 0.05);
    g.stroke();
    g.restore();
  }

  function show(step) {
    t = Math.max(0, Math.min(trace.time, step));
    const p = trace.positions[t];
    moves.value = t;
    el("tick").textContent = fmt(t) + " / " + fmt(trace.time);
    el("location").textContent = "(" + p.x + ", " + p.y + ") " + headings[p.dir];
    el("circuits").textContent = p.circuits + " / " + (trace.n + 4);
    el("next").textContent = t === trace.time ? "Outside the board" :
      (p.black ? "Black · turn left" : "White · turn right");
    el("back").disabled = t === 0;
    el("forward").disabled = el("exit").disabled = t === trace.time;
    el("circuit").disabled = p.circuits === trace.n + 4;
    draw();
  }

  function pause() {
    if (frame !== null) cancelAnimationFrame(frame);
    play.textContent = "Play";
    frame = null;
  }

  function advance(now) {
    fraction += Math.min(150, now - lastTime) * Number(el("rate").value) / 1000;
    lastTime = now;
    const delta = Math.floor(fraction);
    fraction -= delta;
    if (delta) show(t + delta);
    if (t === trace.time) pause();
    else frame = requestAnimationFrame(advance);
  }

  function setup() {
    pause();
    trace = makeTrace(Number(cols.value));
    moves.max = trace.time;
    el("width").textContent = trace.N + " columns";
    el("explain").textContent = "n = " + trace.n + " · " + trace.width + " active columns · " +
      (trace.N - trace.width) + " extra white";
    el("guarantee").textContent = fmt(trace.lower);
    el("clock").textContent = fmt(trace.time);
    el("ceiling").textContent = fmt(trace.upper);
    el("mask").textContent = trace.positions[0].masks.join(" ");
    show(0);
  }

  play.onclick = () => {
    if (frame !== null) return pause();
    if (t === trace.time) show(0);
    fraction = 0;
    lastTime = performance.now();
    play.textContent = "Pause";
    frame = requestAnimationFrame(advance);
  };
  const jump = get => () => { pause(); show(get()); };
  el("back").onclick = jump(() => t - 1);
  el("forward").onclick = jump(() => t + 1);
  el("reset").onclick = jump(() => 0);
  el("exit").onclick = jump(() => trace.time);
  el("circuit").onclick = jump(() => trace.returns.find(s => s > t) ?? trace.time);
  moves.oninput = jump(() => Number(moves.value));
  cols.oninput = setup;
  el("inspect").onclick = () => {
    cols.value = 42;
    setup();
    show(32);
  };
  const scale = el("scale");
  scale.oninput = () => {
    const N = Math.round(10 ** Number(scale.value));
    const data = endpoints(N);
    el("scale-width").textContent = fmt(N) + " columns";
    scale.setAttribute("aria-valuetext", fmt(N) + " columns");
    el("interval-bar").style.left = data.left + "%";
    el("interval-bar").style.width = data.span + "%";
    el("ratio-range").textContent = data.lower + " ≤ S(5,N)/N² ≤ " + data.upper;
  };
  scale.oninput();
  window.addEventListener("resize", draw);
  document.addEventListener("visibilitychange", () => { if (document.hidden) pause(); });
  setup();
  if (document.fonts) document.fonts.ready.then(draw);
}

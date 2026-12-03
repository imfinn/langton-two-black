(() => {
  const canvas = document.querySelector("#board");
  const ctx = canvas.getContext("2d");
  if (!ctx) return;
  const byId = (id) => document.getElementById(id);
  const directions = [[0, 1], [1, 0], [0, -1], [-1, 0]];
  const headings = ["north", "east", "south", "west"];
  const format = new Intl.NumberFormat("en-US");
  let masks, poses, time, animation, lastFrame;

  function initialBoard(n) {
    const west = [13, 11, 22], east = [30, 10, 30, 11, 30];
    for (let k = n; k >= 2; --k) {
      for (let j = 0; j < k; ++j) west.push(17, 7);
      west.push(8, k === 2 ? 18 : 22);
    }
    west.push(17, 7, 9, 22);
    for (let k = n - 1; k >= 1; --k) {
      for (let j = 0; j < k; ++j) east.push(14, 24);
      east.push(...(k === 1 ? [10, 30, 8, 24, 13, 26] : [10, 30, 11, 30]));
    }
    return west.reverse().concat(east);
  }

  function load(n, padding = 0) {
    pause();
    masks = initialBoard(n);
    let x = masks.length / 2, y = 1, h = 1;
    masks.push(...Array(padding).fill(0));
    const replay = masks.slice();
    poses = [[x, y, h]];
    while (x >= 0 && x < masks.length && y >= 0 && y < 5) {
      const black = (replay[x] & (1 << y)) !== 0;
      replay[x] ^= 1 << y;
      h = (h + (black ? 3 : 1)) % 4;
      x += directions[h][0];
      y += directions[h][1];
      poses.push([x, y, h]);
    }
    time = 0;
    byId("time").max = poses.length - 1;
    byId("board-name").textContent = "5 rows × " + masks.length + " columns";
    draw();
  }

  function seek(next) {
    const target = Math.max(0, Math.min(next, poses.length - 1));
    // Reversing a cell flip uses the same XOR operation as the forward update.
    for (let i = Math.min(time, target); i < Math.max(time, target); ++i) {
      const [x, y] = poses[i];
      masks[x] ^= 1 << y;
    }
    time = target;
    draw();
  }

  function draw() {
    const cssWidth = canvas.parentElement.clientWidth;
    const cell = cssWidth / (masks.length + 2);
    const scale = window.devicePixelRatio || 1;
    canvas.width = Math.round(cssWidth * scale);
    canvas.height = Math.round(cell * 8 * scale);
    ctx.setTransform(scale, 0, 0, scale, 0, 0);
    ctx.fillStyle = "#edebfa";
    ctx.fillRect(0, 0, cssWidth, cell * 8);
    for (let x = 0; x < masks.length; ++x) {
      for (let y = 0; y < 5; ++y) {
        ctx.fillStyle = (masks[x] & (1 << y)) ? "#282c45" : "#fff";
        ctx.fillRect(cell * (x + 1), cell * (6 - y), cell, cell);
        ctx.strokeStyle = "#b9b7cc";
        ctx.lineWidth = Math.min(.8, cell / 18);
        ctx.strokeRect(cell * (x + 1), cell * (6 - y), cell, cell);
      }
    }
    const [x, y, h] = poses[time];
    ctx.save();
    ctx.translate(cell * (x + 1.5), cell * (6.5 - y));
    ctx.rotate((h - 1) * Math.PI / 2);
    ctx.beginPath();
    ctx.moveTo(cell * .38, 0);
    ctx.lineTo(-cell * .26, -cell * .29);
    ctx.lineTo(-cell * .26, cell * .29);
    ctx.closePath();
    ctx.fillStyle = "#c2ec5d";
    ctx.fill();
    ctx.strokeStyle = "#17182d";
    ctx.lineWidth = Math.max(1, cell * .035);
    ctx.stroke();
    ctx.restore();
    const atEnd = time === poses.length - 1;
    const pose = (atEnd ? "First exit · " : "") + "Column " + x + " · Row " + y + " · Facing " + headings[h];
    byId("pose").textContent = pose;
    canvas.setAttribute("aria-label", "Update " + time + ". " + pose);
    byId("time").value = time;
    byId("time-label").textContent = format.format(time) + " / " + format.format(poses.length - 1);
    byId("step").disabled = atEnd;
    byId("exit").disabled = atEnd;
    if (atEnd) byId("play").textContent = "Replay";
  }

  function pause() {
    cancelAnimationFrame(animation);
    animation = null;
    byId("play").textContent = "Play";
  }
  function frame(now) {
    const count = Math.floor((now - lastFrame) / 10);
    if (count > 0) {
      lastFrame += count * 10;
      seek(time + count);
    }
    if (time < poses.length - 1) animation = requestAnimationFrame(frame);
    else animation = null;
  }
  byId("play").addEventListener("click", () => {
    if (animation) { pause(); return; }
    if (time === poses.length - 1) seek(0);
    byId("play").textContent = "Pause";
    lastFrame = performance.now();
    animation = requestAnimationFrame(frame);
  });
  byId("step").addEventListener("click", () => { pause(); seek(time + 1); });
  byId("exit").addEventListener("click", () => { pause(); seek(poses.length - 1); });
  byId("time").addEventListener("input", (e) => { pause(); seek(Number(e.target.value)); });
  byId("family").addEventListener("change", (e) => {
    const option = e.target.selectedOptions[0];
    load(Number(option.dataset.family || option.value), Number(option.dataset.padding || 0));
  });
  byId("board-fallback").hidden = true;
  byId("controls").hidden = false;
  canvas.hidden = false;
  load(2);
  window.addEventListener("resize", draw);
})();

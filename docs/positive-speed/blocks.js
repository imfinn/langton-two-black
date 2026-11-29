(() => {
  if (typeof positiveSpeedWindow === "undefined") return;

  const canvas = document.querySelector("#block-canvas");
  const ctx = canvas.getContext("2d");
  if (!ctx) return;

  const { head, frontier } = positiveSpeedWindow;
  const duration = head.length - 1;
  const slider = document.querySelector("#block-size");
  const sizeOutput = document.querySelector("#block-size-value");
  const depthOutput = document.querySelector("#block-depth");
  const blockOutput = document.querySelector("#charged-blocks");
  const gainOutput = document.querySelector("#charged-gain");
  const remainder = document.querySelector("#block-remainder");
  const headColour = "#6d40cc";
  const frontierColour = "#2f694c";
  const background = "#fbfaff";

  function splitWindow(length) {
    const threshold = length + 1;
    const blocks = [];
    for (let start = 0; start < duration; start += length) {
      const end = Math.min(start + length, duration);
      const arrivals = [];
      for (let t = start + 1; t <= end; t += 1) {
        if (head[t] === head[t - 1] - 1 && frontier[t] - head[t] >= threshold) {
          arrivals.push(t);
        }
      }
      blocks.push({
        start,
        end,
        arrivals,
        full: end - start === length,
        gain: frontier[end] - frontier[start],
      });
    }
    return blocks;
  }

  function stroke(points, colour, width) {
    ctx.beginPath();
    points.forEach(([x, y], i) => {
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    });
    ctx.strokeStyle = colour;
    ctx.lineWidth = width;
    ctx.stroke();
  }

  function plot(blocks) {
    const bounds = canvas.getBoundingClientRect();
    const { width, height } = bounds;
    if (!width || !height) return;
    const scale = Math.min(2, window.devicePixelRatio || 1);
    canvas.width = Math.round(width * scale);
    canvas.height = Math.round(height * scale);
    ctx.setTransform(scale, 0, 0, scale, 0, 0);
    ctx.fillStyle = background;
    ctx.fillRect(0, 0, width, height);

    const left = 43;
    const right = width - 20;
    const top = 20;
    const bottom = height - 52;
    const min = -5;
    const max = 16;
    const x = (t) => left + (right - left) * t / duration;
    const y = (q) => bottom - (bottom - top) * (q - min) / (max - min);
    ctx.lineJoin = "round";
    ctx.lineCap = "round";

    for (const block of blocks) {
      if (block.full && (block.arrivals.length || block.gain)) {
        ctx.fillStyle = block.arrivals.length ? "#ede1fd" : "#eaf5d8";
        ctx.fillRect(x(block.start), top, x(block.end) - x(block.start), bottom - top);
      }
      stroke([[x(block.start), top], [x(block.start), bottom]], "#dbd8e9", 1);
    }
    stroke([[right, top], [right, bottom]], "#dbd8e9", 1);

    ctx.font = "13px Inter, system-ui, sans-serif";
    ctx.textBaseline = "middle";
    ctx.textAlign = "right";
    for (const q of [-5, 0, 5, 10, 15]) {
      stroke([[left, y(q)], [right, y(q)]], "#ded9ef", 1);
      ctx.fillStyle = "#4b4b66";
      ctx.fillText(String(q), left - 9, y(q));
    }

    ctx.textAlign = "center";
    const timeTicks = width < 450 ? [0, 96, 192] : [0, 48, 96, 144, 192];
    for (const t of timeTicks) {
      ctx.fillStyle = "#4b4b66";
      ctx.fillText(String(t), x(t), bottom + 15);
    }
    ctx.fillText("Steps into window", (left + right) / 2, bottom + 36);

    stroke(head.map((q, t) => [x(t), y(q)]), headColour, 2);
    stroke(frontier.map((q, t) => [x(t), y(q)]), frontierColour, 2.65);
    for (const { arrivals } of blocks) {
      for (const t of arrivals) {
        ctx.beginPath();
        ctx.arc(x(t), y(head[t]), 3.25, 0, 2 * Math.PI);
        ctx.fillStyle = "#5b33b8";
        ctx.fill();
        ctx.strokeStyle = background;
        ctx.lineWidth = 1;
        ctx.stroke();
      }
    }
  }

  function update() {
    const length = Number(slider.value);
    const blocks = splitWindow(length);
    const full = blocks.filter((block) => block.full);
    const charged = full.filter((block) => block.arrivals.length > 0);
    const chargedGain = charged.reduce((total, block) => total + block.gain, 0);
    const remaining = duration % length;
    sizeOutput.value = `${length} steps`;
    slider.setAttribute("aria-valuetext", `${length} steps`);
    depthOutput.value = String(length + 1);
    blockOutput.value = `${charged.length} of ${full.length}`;
    gainOutput.value = String(chargedGain);
    remainder.textContent = remaining
      ? `${full.length} full blocks of ${length} steps and a remainder of ${remaining} steps.`
      : `${full.length} full blocks of ${length} steps.`;
    canvas.setAttribute("aria-label",
      `Head and frontier over 192 steps. With blocks of ${length}, ${charged.length} full blocks contain deep steps and together gain ${chargedGain}.`);
    plot(blocks);
  }

  document.querySelector("#block-poster").hidden = true;
  document.querySelector("#static-block-note").hidden = true;
  canvas.hidden = false;
  document.querySelector("#block-controls").hidden = false;
  slider.addEventListener("input", update);
  window.addEventListener("resize", update);
  update();
})();

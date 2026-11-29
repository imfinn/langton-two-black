(() => {
  if (typeof standardHighwayCycle === "undefined") return;

  const canvas = document.querySelector("#cycle-canvas");
  const ctx = canvas.getContext("2d");
  if (!ctx) return;

  const { seed, frames } = standardHighwayCycle;
  const period = frames.length - 1;
  const pose = {
    position: document.querySelector("#ant-position"),
    heading: document.querySelector("#ant-heading"),
    turn: document.querySelector("#ant-turn"),
  };
  const slider = document.querySelector("#cycle-step");
  const stepDisplay = document.querySelector("#step-display");
  const playButton = document.querySelector("#play-cycle");
  const previousButton = document.querySelector("#back-step");
  const nextButton = document.querySelector("#next-step");
  const directions = ["north", "east", "south", "west"];
  const logicalWidth = 960;
  const logicalHeight = 760;
  const cellSize = 60;
  const tickDuration = 110;
  let step = 0;
  let playback = null;

  function point(x, y) {
    return [logicalWidth / 2 + (x - 2) * cellSize, logicalHeight / 2 - (y - 3) * cellSize];
  }

  function drawGrid() {
    ctx.fillStyle = "#f1f0fa";
    ctx.fillRect(0, 0, logicalWidth, logicalHeight);
    ctx.strokeStyle = "#dcd9ee";
    ctx.lineWidth = 2;
    ctx.beginPath();
    for (let x = -3.5; x <= 7.5; x += 1) {
      ctx.moveTo(...point(x, -2.5));
      ctx.lineTo(...point(x, 8.5));
    }
    for (let y = -2.5; y <= 8.5; y += 1) {
      ctx.moveTo(...point(-3.5, y));
      ctx.lineTo(...point(7.5, y));
    }
    ctx.stroke();
  }

  function paintAt(t) {
    const paint = new Map(seed.map(([x, y]) => [`${x},${y}`, [x, y]]));
    for (let i = 0; i < t; i += 1) {
      const [x, y] = frames[i];
      const cell = `${x},${y}`;
      if (paint.has(cell)) paint.delete(cell);
      else paint.set(cell, [x, y]);
    }
    return paint.values();
  }

  function drawPath() {
    if (step === 0) return;
    ctx.strokeStyle = "#a788fa";
    ctx.lineWidth = 9;
    ctx.lineJoin = "round";
    ctx.lineCap = "round";
    ctx.beginPath();
    ctx.moveTo(...point(...frames[0]));
    for (let i = 1; i <= step; i += 1) {
      const [x, y] = frames[i];
      ctx.lineTo(...point(x, y));
    }
    ctx.stroke();
  }

  function drawAnt(x, y, heading) {
    ctx.save();
    ctx.translate(...point(x, y));
    ctx.rotate(heading * Math.PI / 2);
    ctx.fillStyle = "#dcf98c";
    ctx.strokeStyle = "#202642";
    ctx.lineWidth = 3;
    ctx.beginPath();
    ctx.arc(0, 0, 21, 0, 2 * Math.PI);
    ctx.fill();
    ctx.stroke();
    ctx.fillStyle = "#202642";
    ctx.beginPath();
    ctx.moveTo(0, -14);
    ctx.lineTo(10, 9);
    ctx.lineTo(0, 5);
    ctx.lineTo(-10, 9);
    ctx.closePath();
    ctx.fill();
    ctx.restore();
  }

  function draw() {
    ctx.setTransform(canvas.width / logicalWidth, 0, 0, canvas.height / logicalHeight, 0, 0);
    drawGrid();
    ctx.fillStyle = "#242947";
    const size = cellSize - 5;
    for (const [x, y] of paintAt(step)) {
      const [cx, cy] = point(x, y);
      ctx.fillRect(cx - size / 2, cy - size / 2, size, size);
    }
    drawPath();
    const [x, y, heading] = frames[step];
    drawAnt(x, y, heading);
  }

  function goTo(t) {
    step = Math.max(0, Math.min(t, period));
    const [x, y, heading, readBlack] = frames[step];
    slider.value = step;
    slider.setAttribute("aria-valuetext", `Step ${step} of ${period}`);
    stepDisplay.value = `${step} / ${period}`;
    pose.position.textContent = `(${x}, ${y})`;
    pose.heading.textContent = directions[heading];
    pose.turn.textContent = readBlack ? "left" : "right";
    previousButton.disabled = step === 0;
    nextButton.disabled = step === period;
    draw();
  }

  function pause() {
    if (playback !== null) cancelAnimationFrame(playback);
    playback = null;
    playButton.textContent = "Play";
  }

  function togglePlayback() {
    if (playback !== null) {
      pause();
      return;
    }
    if (step === period) goTo(0);
    playButton.textContent = "Pause";
    const from = step;
    const start = performance.now();
    function update(now) {
      const next = Math.min(period, from + Math.floor((now - start) / tickDuration));
      if (next !== step) goTo(next);
      if (next === period) pause();
      else playback = requestAnimationFrame(update);
    }
    playback = requestAnimationFrame(update);
  }

  function seek(t) {
    pause();
    goTo(t);
  }

  function resize() {
    const bounds = canvas.getBoundingClientRect();
    const scale = Math.min(2, window.devicePixelRatio || 1);
    const width = Math.round(bounds.width * scale);
    const height = Math.round(bounds.height * scale);
    if (!width || !height || (canvas.width === width && canvas.height === height)) return;
    canvas.width = width;
    canvas.height = height;
    draw();
  }

  slider.max = period;
  slider.addEventListener("input", () => seek(Number(slider.value)));
  playButton.addEventListener("click", togglePlayback);
  previousButton.addEventListener("click", () => seek(step - 1));
  nextButton.addEventListener("click", () => seek(step + 1));
  document.addEventListener("visibilitychange", () => {
    if (document.hidden) pause();
  });
  window.addEventListener("resize", resize);

  goTo(0);
  document.querySelector("#cycle-poster").hidden = true;
  canvas.hidden = false;
  document.querySelector("#cycle-controls").hidden = false;
  resize();
})();

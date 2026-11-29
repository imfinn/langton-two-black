#!/usr/bin/env python3
"""Render the companion page's figures from the reference seed and ant rule."""
from __future__ import annotations

import json
from pathlib import Path
import re

from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / "docs" / "shortest-highway" / "assets"
STANDARD = ROOT / "shortest_highway" / "ShortestHighway" / "Standard.lean"
PERIOD = 104
DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))
PITCH = (2, 2)
BLANK_CHECKPOINT = 12_080
BLANK_SNAPSHOT = 15_600


def reference_seed():
    source = STANDARD.read_text().split("def starter", 1)[1].split("def reference", 1)[0]
    paint = source[source.index("[") + 1 : source.index("]")]
    cells = [tuple(map(int, cell)) for cell in re.findall(r"\((-?\d+),\s*(-?\d+)\)", paint)]
    assert re.search(r"⟨\(0,0\),\s*\.north", source) and len(set(cells)) == 14
    assert f"def pitch : Pos := ({PITCH[0]},{PITCH[1]})" in STANDARD.read_text()
    return cells


def simulate(seed, steps):
    """Return the pose and cell colour before each update, and the final paint."""
    black = set(seed)
    x = y = heading = 0
    frames = []
    for step in range(steps + 1):
        cell = (x, y)
        read_black = cell in black
        frames.append((x, y, heading, int(read_black)))
        if step == steps:
            break
        black.symmetric_difference_update((cell,))
        heading = (heading + (-1 if read_black else 1)) % 4
        dx, dy = DIRECTIONS[heading]
        x, y = x + dx, y + dy
    return frames, black


def assert_translation(frames, start, offset):
    dx, dy = offset
    assert start + PERIOD < len(frames)
    for (x, y, heading, read), following in zip(frames[start:], frames[start + PERIOD:]):
        assert (x + dx, y + dy, heading, read) == following


def cell(draw, centre, size, fill, *, outline=None, width=1):
    x, y = centre
    radius = size / 2
    draw.rectangle((x - radius, y - radius, x + radius, y + radius),
                   fill=fill, outline=outline, width=width)


def ring(draw, centre, radius, fill, outline=None, width=1):
    x, y = centre
    draw.ellipse((x - radius, y - radius, x + radius, y + radius),
                 fill=fill, outline=outline, width=width)


def arrow(draw, centre, heading, radius, fill):
    forward_x, forward_y = DIRECTIONS[heading]
    forward_y = -forward_y
    right_x, right_y = -forward_y, forward_x
    x, y = centre
    corners = [(x + radius * (front * forward_x + side * right_x),
                y + radius * (front * forward_y + side * right_y))
               for front, side in [(1, 0), (-0.7, 0.68), (-0.35, 0), (-0.7, -0.68)]]
    draw.polygon(corners, fill=fill)


def draw_repetitions(frames, seed):
    width, height, spacing = 1200, 1040, 65
    image = Image.new("RGB", (width, height), "#14192e")
    draw = ImageDraw.Draw(image)
    centre_x, centre_y = 580, 506
    min_x, max_x, min_y, max_y = -4, 12, -3, 13

    def point(x, y):
        return (centre_x + (x - 4) * spacing, centre_y - (y - 5) * spacing)

    for x in range(min_x, max_x + 1):
        draw.line([point(x - 0.5, -3), point(x - 0.5, 13)], fill="#282e49", width=2)
    for y in range(min_y, max_y + 1):
        draw.line([point(-4, y - 0.5), point(12, y - 0.5)], fill="#282e49", width=2)
    for x, y in seed:
        cell(draw, point(x, y), spacing - 9, "#212849")
    for block, colour, line_width in [(2, "#454b87", 26), (1, "#7869e9", 20), (0, "#c4a9ff", 11)]:
        line = [point(x, y) for x, y, _, _ in frames[block * PERIOD:(block + 1) * PERIOD + 1]]
        draw.line(line, fill=colour, width=line_width, joint="curve")
        for joint in set(line):
            ring(draw, joint, line_width / 2, colour)
    start = point(*frames[0][:2])
    finish = point(*frames[PERIOD][:2])
    for i in range(1, 10):
        q = i / 10
        ring(draw, (start[0] + q * (finish[0] - start[0]), start[1] + q * (finish[1] - start[1])),
             3, "#dcf98c")
    ring(draw, start, 18, "#14192e", "#dcf98c", 5)
    ring(draw, finish, 26, "#dcf98c")
    arrow(draw, finish, frames[PERIOD][2], 19, "#14192e")
    image.save(ASSETS / "three-periods.png", optimize=True)


def draw_blank_board(frames, black):
    width, height = 1080, 850
    image = Image.new("RGB", (width, height), "#eeedf8")
    draw = ImageDraw.Draw(image)
    x_min, x_max = min(x for x, _ in black), max(x for x, _ in black)
    y_min, y_max = min(y for _, y in black), max(y for _, y in black)
    scale = min((width - 148) / (x_max - x_min + 1), (height - 132) / (y_max - y_min + 1))

    def point(x, y):
        return (width / 2 + scale * (x - (x_min + x_max) / 2),
                height / 2 - scale * (y - (y_min + y_max) / 2))

    for x in range(20, width, 34):
        for y in range(21, height, 34):
            ring(draw, (x, y), 1.3, "#d8d6eb")
    highway_cells = {(x, y) for x, y, _, _ in frames[BLANK_CHECKPOINT:]}
    for x, y in black:
        colour = "#5d3dd7" if (x, y) in highway_cells else "#202642"
        cell(draw, point(x, y), scale - 0.85, colour)
    x, y, direction, _ = frames[-1]
    ring(draw, point(x, y), 15, "#dcf98c", "#202642", 3)
    arrow(draw, point(x, y), direction, 10, "#202642")
    image.save(ASSETS / "blank-board.webp", lossless=True)


def draw_start(seed, frame):
    width, height = 960, 760
    image = Image.new("RGB", (width, height), "#f1f0fa")
    draw = ImageDraw.Draw(image)
    scale = 60

    def point(x, y):
        return (width / 2 + (x - 2) * scale, height / 2 - (y - 3) * scale)

    for x in range(-3, 9):
        draw.line([point(x - 0.5, -2.5), point(x - 0.5, 8.5)], fill="#dcd9ee", width=2)
    for y in range(-2, 10):
        draw.line([point(-3.5, y - 0.5), point(7.5, y - 0.5)], fill="#dcd9ee", width=2)
    for x, y in seed:
        cell(draw, point(x, y), scale - 5, "#242947")
    x, y, direction, _ = frame
    ring(draw, point(x, y), 21, "#dcf98c", "#202642", 3)
    arrow(draw, point(x, y), direction, 15, "#202642")
    image.save(ASSETS / "reference-seed.webp", lossless=True)


def draw_mark():
    image = Image.new("RGBA", (64, 64))
    draw = ImageDraw.Draw(image)
    draw.rounded_rectangle((1, 1, 62, 62), radius=13, fill="#14192e")
    for (x, y), fill in [((20, 20), "#14192e"), ((43, 20), "#c4a9ff"),
                         ((20, 43), "#dcf98c"), ((43, 43), "#14192e")]:
        cell(draw, (x, y), 15, fill, outline="#c4a9ff", width=2)
    image.save(ASSETS / "grid-mark.png", optimize=True)


def main():
    ASSETS.mkdir(exist_ok=True, parents=True)
    seed = reference_seed()
    frames, _ = simulate(seed, 3 * PERIOD)
    assert_translation(frames, 0, PITCH)
    blank_frames, black = simulate([], BLANK_SNAPSHOT)
    assert_translation(blank_frames, BLANK_CHECKPOINT, (-2, -2))
    draw_repetitions(frames, seed)
    draw_blank_board(blank_frames, black)
    draw_start(seed, frames[0])
    draw_mark()
    cycle = {"seed": seed, "frames": frames[: PERIOD + 1]}
    (ASSETS / "reference-cycle.js").write_text(
        "// Generated by scripts/render_shortest_highway.py.\n"
        "const standardHighwayCycle = " + json.dumps(cycle, separators=(",", ":")) + ";\n"
    )
    print(f"Rendered three figures and {len(cycle['frames'])} reference frames.")


if __name__ == "__main__":
    main()

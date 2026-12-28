#!/usr/bin/env python3
"""Draw the figures of docs/mechanics.md as SVG files beside this script.

    python3 docs/mechanics-guide/figures.py            # write them
    python3 docs/mechanics-guide/figures.py --check    # exit status 1 if one is out of date

The curves are computed here from the formulas of the guide; single numbers are the guide's checked
output. Standard library only.
"""

from __future__ import annotations

import math
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent)]

from guide_svg import BLUE, GRID, INK, ORANGE, PALE, SOFT, Svg, num, write  # noqa: E402


def axes(s: Svg, box, xs, ys, fx, fy) -> tuple:
    """A grid with its numbers; gives the two scales. ``box``: x0, x1, y0, y1 on the page."""
    x0, x1, y0, y1 = box
    px = lambda v: x0 + (x1 - x0) * (v - xs[0]) / (xs[-1] - xs[0])      # noqa: E731
    py = lambda v: y1 - (y1 - y0) * (v - ys[0]) / (ys[-1] - ys[0])      # noqa: E731
    for v in ys:
        s.line(x0, py(v), x1, py(v), GRID, 1)
        s.text(x0 - 8, py(v) + 5, fy(v), 13, "end", SOFT)
    for v in xs:
        s.text(px(v), y1 + 18, fx(v), 13, "middle", SOFT)
    return px, py


def spring(s: Svg, x: float, y0: float, y1: float, turns: int = 6, wide: float = 9) -> None:
    """A vertical coil spring."""
    lead = (y1 - y0) / 8
    step = (y1 - y0 - 2 * lead) / (2 * turns)
    coil = [(x + (wide if i % 2 else -wide), y0 + lead + step * (i + 0.5))
            for i in range(2 * turns)]
    s.path([(x, y0), (x, y0 + lead), *coil, (x, y1 - lead), (x, y1)], INK, 1.8)


def corner_or_peak() -> Svg:
    s = Svg(334, "The peak of a resonance lies between the ends of the speed range")

    def amp(w):
        return 1000 * 0.01 * w**2 / math.sqrt((1e6 - 100 * w**2)**2 + (2000 * w)**2)
    s.text(8, 18, "Vibration (mm)", 14, bold=True)
    px, py = axes(s, (52, 424, 34, 262), [80, 90, 100, 110, 120],
                  [0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6], str, lambda v: num(v, 1))
    s.path([(px(80 + i / 5), py(amp(80 + i / 5))) for i in range(201)], BLUE, 3)
    s.line(px(80), py(0.35), px(120), py(0.35), ORANGE, 2, "6 4")
    s.text(px(80) + 4, py(0.35) - 7, "limit", 13)
    for w in (80, 120):
        s.dot(px(w), py(amp(w)), 6, INK)
    s.text(px(80) + 10, py(amp(80)) + 20, "calculated: fine", 13)
    s.text(px(120) - 4, py(amp(120)) + 22, "calculated: fine", 13, "end")
    s.text(px(103), py(0.5) - 4, "the peak", 14, bold=True)
    s.text(238, 300, "speed (rad/s)", 13, "middle", SOFT)
    s.text(8, 326, "Two calculations at the ends say nothing about the middle.", 13, fill=SOFT)
    return s


def claims() -> Svg:
    s = Svg(344, "What is proved, and what stays the engineer's task")
    rows = (("The calculation", "limits hold for every value in the ranges", "PROVED", True),
            ("The result of your program", "it solves the equations of the model", "PROVED", True),
            ("The model", "loads, supports, friction: do they fit?", "YOUR TASK", False),
            ("The real machine", "standards, tests, wear, use and misuse", "YOUR TASK", False))
    for i, (t, d, v, done) in enumerate(rows):
        y = 6 + 84 * i
        s.rect(4, y, 432, 72, PALE if done else "#ffffff", BLUE if done else ORANGE, 2, 6,
               "" if done else "6 4")
        s.text(18, y + 29, t, 16, bold=True)
        s.text(18, y + 53, d, 14, fill=SOFT)
        s.text(424, y + 29, v, 14, "end", bold=True)
    return s


def pipeline() -> Svg:
    s = Svg(444, "From your calculation to a proved answer")
    s.box(40, 8, 360, 62, ["Your calculation", "Python, MATLAB, a finite element program"],
          "#ffffff", ORANGE, "6 4")
    s.line(220, 70, 220, 100, arrow=True)
    s.box(40, 102, 360, 62, ["Certificate", "a small file: the claim and the numbers behind it"],
          "#ffffff", INK)
    s.line(220, 164, 220, 194, arrow=True)
    s.box(40, 196, 360, 62, ["englib-check", "calculates again, with exact fractions"])
    s.path([(160, 258), (160, 276), (110, 276), (110, 298)], INK, 1.5)
    s.line(110, 290, 110, 308, arrow=True)
    s.path([(280, 258), (280, 276), (330, 276), (330, 298)], INK, 1.5)
    s.line(330, 290, 330, 308, arrow=True)
    s.box(20, 310, 180, 56, ["Proved", "nothing else happens"])
    s.box(240, 310, 180, 56, ["Not proved", "the reason, often a fix"], "#ffffff", ORANGE, "6 4")
    s.text(220, 400, "The rules of englib-check are proved in Lean:", 14, "middle")
    s.text(220, 420, "if it says “proved”, the claim is true.", 14, "middle", bold=True)
    return s


def rod() -> Svg:
    s = Svg(196, "A round rod pulled at both ends")
    s.rect(110, 44, 220, 40, PALE, INK, 2, 0)
    s.line(108, 64, 24, 64, INK, 3, arrow=True)
    s.line(332, 64, 416, 64, INK, 3, arrow=True)
    s.text(60, 46, "F", 17, "middle", bold=True)
    s.text(380, 46, "F", 17, "middle", bold=True)
    s.line(220, 30, 220, 98, ORANGE, 2, "6 4")
    s.text(220, 22, "cut here", 13, "middle")
    s.add(f'<circle cx="80" cy="148" r="32" fill="{PALE}" stroke="{INK}" stroke-width="2"/>')
    s.line(48, 148, 112, 148, INK, 1.2)
    s.text(80, 142, "d", 16, "middle", bold=True)
    s.text(138, 134, "area π d² / 4", 14)
    s.text(138, 156, "stress = force / area", 14, bold=True)
    s.text(138, 178, "the same at every point of the cut", 13, fill=SOFT)
    return s


def shaft() -> Svg:
    s = Svg(388, "A gearbox shaft with its bending moment and its torque")
    y = 92
    for x0, x1, h in ((36, 74, 26), (74, 178, 32), (178, 254, 40), (254, 340, 32), (340, 408, 29)):
        s.rect(x0, y - h / 2, x1 - x0, h, PALE, INK, 2, 0)
    s.line(12, y, 428, y, SOFT, 1, "10 4 2 4")
    for x in (55, 318):
        s.path([(x, y + 22), (x - 10, y + 38), (x + 10, y + 38)], INK, 1.8, "#ffffff", close=True)
        s.text(x, y + 56, "bearing", 13, "middle")
    s.line(187, 24, 187, 66, INK, 2.5, arrow=True)
    s.text(200, 40, "gear: 4000 N", 14)
    s.text(430, 58, "torque 250 Nm", 14, "end")
    for x, n in ((216, "1"), (156, "2"), (374, "3")):
        s.dot(x, y, 11, BLUE)
        s.text(x, y + 5, n, 14, "middle", "#ffffff", bold=True)
    s.text(8, 180, "bending moment", 14, bold=True)
    s.path([(55, 196), (187, 262), (318, 196)], BLUE, 2.5, PALE, close=True)
    s.text(200, 278, "300 Nm at the gear", 13)
    s.text(8, 308, "torque", 14, bold=True)
    s.rect(187, 318, 221, 24, PALE, BLUE, 2, 0)
    s.text(298, 335, "250 Nm", 13, "middle")
    s.text(8, 376, "1 gear seat    2 shoulder    3 coupling end, with a bore", 13, fill=SOFT)
    return s


def fits() -> Svg:
    s = Svg(276, "Two fits at 40 mm: always a gap, or always an overlap")
    s.text(8, 18, "Difference from 40 mm, in thousandths of a mm", 14, bold=True)

    def py(v):
        return 144 - 1.9 * v
    for v in (-25, 0, 25, 50):
        s.line(52, py(v), 430, py(v), INK if v == 0 else GRID, 1.5 if v == 0 else 1)
        s.text(44, py(v) + 5, num(v, 0), 13, "end", SOFT)
    for x, name, lo, hi, verdict in ((70, "H7/g6", -25, -9, "gap 9 to 50: slides"),
                                     (256, "H7/p6", 26, 42, "overlap 1 to 42: pressed")):
        s.rect(x, py(25), 70, py(0) - py(25), PALE, BLUE, 2, 0)
        s.text(x + 35, py(12) + 5, "hole", 13, "middle")
        s.rect(x + 84, py(hi), 70, py(lo) - py(hi), "url(#h)", ORANGE, 2, 0)
        s.rect(x + 98, py((lo + hi) / 2) - 9, 42, 18, "#ffffff", r=2)
        s.text(x + 119, py((lo + hi) / 2) + 5, "shaft", 13, "middle")
        s.text(x + 77, 224, name, 15, "middle", bold=True)
        s.text(x + 77, 244, verdict, 13, "middle")
    s.text(8, 270, "Each bar holds every size that the drawing allows.", 13, fill=SOFT)
    return s


def three_masses() -> Svg:
    s = Svg(338, "Three masses on springs, and their natural frequencies")
    x, top = 84, 32
    s.rect(x - 60, 20, 120, 12, "url(#h)", INK, 1.5, 0)
    for label, h in (("200 kg", 42), ("100 kg", 36), ("50 kg", 30)):
        spring(s, x, top, top + 40, 4)
        s.rect(x - 46, top + 40, 92, h, PALE, INK, 2, 3)
        s.text(x, top + 45 + h / 2, label, 14, "middle", bold=True)
        top += 40 + h
    s.text(174, 38, "How many frequencies below …?", 14, bold=True)
    x0, x1, y = 206, 424, 214

    def px(f):
        return x0 + (x1 - x0) * f / 40

    def py(n):
        return y - 42 * n
    for n in range(4):
        s.line(x0, py(n), x1, py(n), GRID, 1)
        s.text(x0 - 8, py(n) + 5, str(n), 13, "end", SOFT)
    a, b, c = 9.20, 20.72, 31.71
    s.path([(px(f), py(n)) for f, n in ((0, 0), (a, 0), (a, 1), (b, 1), (b, 2), (c, 2), (c, 3),
                                        (40, 3))], BLUE, 3)
    s.rect(px(24), py(3) - 6, px(26) - px(24), y - py(3) + 6, "url(#h)", ORANGE, 1.5, 0)
    s.text(px(25), py(3) - 14, "motor", 13, "middle")
    for f in (0, 10, 20, 30, 40):
        s.text(px(f), y + 18, str(f), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y + 38, "Hz", 13, "middle", SOFT)
    for i, t in enumerate(("Each step of the staircase is one natural frequency: 9.2, 20.7",
                           "and 31.7 Hz. The count is exact at every place, so no step",
                           "can be hidden.")):
        s.text(8, 294 + 18 * i, t, 13)
    return s


def swing_path() -> list:
    """The pendulum of the guide: time and angle."""
    def f(y):
        return [y[1], -9.81 * math.sin(y[0]) - 0.2 * y[1]]
    out, y, h = [], [1.0, 0.0], 0.01
    for i in range(501):
        out.append((i * h, y[0]))
        k1 = f(y)
        k2 = f([a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f([a + h / 2 * b for a, b in zip(y, k2)])
        k4 = f([a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
    return out


def tube() -> Svg:
    s = Svg(334, "A tube around the computed path holds the true motion of the pendulum")
    s.text(8, 18, "Angle of the load (rad)", 14, bold=True)
    px, py = axes(s, (52, 424, 34, 256), [0, 1, 2, 3, 4, 5], [-1, -0.5, 0, 0.5, 1], str,
                  lambda v: num(v, 1))
    path, band = swing_path(), 0.05
    s.path([(px(t), py(a + band)) for t, a in path]
           + [(px(t), py(a - band)) for t, a in reversed(path)], "#9dbce0", 1, PALE, close=True)
    s.path([(px(t), py(a)) for t, a in path], BLUE, 2.5)
    s.line(px(0), py(-0.95), px(5), py(-0.95), ORANGE, 2, "6 4")
    s.text(px(5), py(-0.95) - 7, "limit −0.95", 13, "end")
    s.text(238, 294, "time (s)", 13, "middle", SOFT)
    s.text(8, 324, "The tube is drawn about ten times wider than the proved one.", 13, fill=SOFT)
    return s


def two_guesses() -> Svg:
    s = Svg(290, "Two guesses catch the exact solution between them")
    s.box(8, 14, 200, 66, ["Displacements", "from your program"], PALE, BLUE)
    s.box(232, 14, 200, 66, ["Stresses in balance", "from a second calculation"], PALE, BLUE)
    s.line(106, 80, 106, 134, arrow=True)
    s.line(334, 80, 334, 134, arrow=True)
    y = 148
    s.line(60, y, 380, y, INK, 2)
    s.dot(106, y, 8, BLUE)
    s.dot(334, y, 8, BLUE)
    s.dot(232, y, 8, ORANGE)
    s.text(220, y - 18, "exact solution", 14, "middle", bold=True)
    s.text(232, y + 26, "unknown, but here", 13, "middle")
    s.line(220, 198, 330, 198, INK, 1.5, arrow=True)
    s.line(220, 198, 110, 198, INK, 1.5, arrow=True)
    s.text(220, 218, "this distance can be calculated exactly", 13, "middle")
    s.text(8, 254, "The error of the program cannot be larger than the distance", 13)
    s.text(8, 272, "between the two guesses. If both are good, the limit is small.", 13)
    return s


def spring_law() -> Svg:
    """What is left of the measured force after the best straight line, 3.375 x."""
    s = Svg(350, "What a straight line cannot explain in the measurements of a spring")
    s.text(8, 18, "Force minus the best straight line (kN)", 14, bold=True)
    px, py = axes(s, (58, 424, 34, 262), [-1, -0.5, 0, 0.5, 1],
                  [-0.15, -0.1, -0.05, 0, 0.05, 0.1, 0.15], lambda v: num(v, 1), num)
    s.rect(px(-1), py(0.02), px(1) - px(-1), py(-0.02) - py(0.02), "url(#h)", ORANGE, 1.5, 0)

    def left(x):
        return 0.5 * x**3 - 0.375 * x
    s.path([(px(i / 50), py(left(i / 50))) for i in range(-50, 51)], BLUE, 2.5)
    rng = random.Random(1)
    for i in range(-10, 11):
        s.dot(px(i / 10), py(left(i / 10) + rng.uniform(-0.01, 0.01)), 5, INK)
    s.text(px(-0.78), py(-0.1), "found: 3.0 x + 0.5 x³", 14, bold=True)
    s.text(px(-0.78), py(-0.122), "fits all 21 points", 13)
    s.text(241, 300, "position (mm)", 13, "middle", SOFT)
    s.rect(12, 314, 20, 12, "url(#h)", ORANGE, 1.5, 0)
    s.text(40, 325, "error of the measurement: a straight line would have to", 13)
    s.text(40, 343, "pass here. No straight line does: this is proved.", 13)
    return s


def ground(s: Svg, x0: float, x1: float, y: float) -> None:
    """A line with short strokes under it."""
    s.line(x0, y, x1, y, INK, 2)
    x = x0 + 4
    while x < x1:
        s.line(x, y, x - 6, y + 7, SOFT, 1)
        x += 11


def ladder() -> Svg:
    s = Svg(336, "A ladder with a person at the top, and the forces on it")
    x0, y0, k = 96, 286, 56                    # the corner of the room, and the scale

    def at(x, y):
        return x0 + k * x, y0 - k * y
    s.rect(x0 - 16, 24, 16, y0 - 24, "url(#h)", "none", 0, 0)
    s.line(x0, 24, x0, y0, INK, 2)
    ground(s, x0, 424, y0)
    foot, top, mid = at(3, 0), at(0, 4), at(1.5, 2)
    s.line(*foot, *top, BLUE, 6)
    s.line(top[0], top[1], top[0] + 74, top[1], ORANGE, 2.5, arrow=True)
    s.text(top[0] + 80, top[1] + 5, "wall 675 N", 14, bold=True)
    s.line(top[0] + 8, top[1] + 4, top[0] + 8, top[1] + 66, INK, 2.5, arrow=True)
    s.text(top[0] + 66, top[1] + 58, "person 800 N", 14)
    s.line(mid[0], mid[1], mid[0], mid[1] + 36, INK, 2.5, arrow=True)
    s.text(mid[0] + 32, mid[1] + 12, "ladder 200 N", 14)
    s.line(foot[0] + 74, foot[1] - 8, foot[0] + 8, foot[1] - 8, ORANGE, 2.5, arrow=True)
    s.text(foot[0] + 22, foot[1] - 18, "friction 675 N", 14, bold=True)
    s.line(foot[0], foot[1] + 44, foot[0], foot[1] + 4, INK, 2.5, arrow=True)
    s.text(foot[0] + 10, foot[1] + 36, "floor 1000 N", 14)
    s.text(x0 - 24, y0 - 2 * k, "4 m", 14, "end")
    s.text(x0 + 1.4 * k, y0 + 24, "3 m", 14, "middle")
    return s


def fixture() -> Svg:
    s = Svg(290, "A part held by supports, stops and clamps while a tool cuts it")
    s.path([(92, 130), (300, 130), (300, 220), (92, 220)], INK, 2, PALE, close=True)
    s.path([(92, 130), (150, 92), (358, 92), (300, 130)], INK, 2, "#ffffff", close=True)
    s.path([(300, 130), (358, 92), (358, 182), (300, 220)], INK, 2, PALE, close=True)
    for x in (126, 266):
        s.path([(x, 222), (x - 12, 246), (x + 12, 246)], INK, 1.8, "#ffffff", close=True)
    s.text(196, 262, "supports", 14, "middle")
    s.path([(90, 176), (66, 164), (66, 188)], INK, 1.8, "#ffffff", close=True)
    s.text(58, 181, "stop", 14, "end")
    for x in (170, 288):
        s.line(x, 46, x, 106, BLUE, 4, arrow=True)
    s.text(158, 60, "clamps: 1375 N each", 14, "end", bold=True)
    s.line(226, 111, 282, 111, ORANGE, 2.5, arrow=True)
    s.line(226, 111, 196, 122, ORANGE, 2.5, arrow=True)
    s.line(226, 111, 226, 76, ORANGE, 2.5, arrow=True)
    s.text(222, 66, "tool", 14, "middle", bold=True)
    s.text(8, 284, "The tool pushes with up to 400 N in every direction, along the cut.", 13,
           fill=SOFT)
    return s


def arch() -> Svg:
    """A half circle of 0.108 times the radius, and the line of thrust that just fits."""
    s = Svg(292, "The thinnest arch that can stand, with its line of thrust")
    t, r, cx, cy = 0.1075, 178, 220, 222
    lo, hi = 1 - t / 2, 1 + t / 2

    def at(rho, a):
        return cx + r * rho * math.sin(a), cy - r * rho * math.cos(a)
    turn = [math.pi * (i / 120 - 0.5) for i in range(121)]
    s.path([at(hi, a) for a in turn] + [at(lo, a) for a in reversed(turn)], INK, 1.5, PALE,
           close=True)
    for i in range(1, 31):
        a = math.pi * (i / 31 - 0.5)
        s.line(*at(lo, a), *at(hi, a), SOFT, 0.8)
    push = (hi * math.pi / 2 - 1) / hi           # so that the line starts and ends outside
    line = [at((push * hi + 1 - math.cos(a)) / (a * math.sin(a) + push * math.cos(a)), a)
            for a in turn]
    s.path(line, ORANGE, 3)
    ground(s, 8, 432, cy)
    s.line(cx, cy, *at(1, -0.5), SOFT, 1.2)
    s.text(cx - 34, cy - 62, "radius", 13, "end")
    s.text(cx + 14, cy - 86, "line of thrust", 14, bold=True)
    s.line(cx + 60, cy - 100, *at(0.985, 0.42), ORANGE, 1.5)
    s.text(cx, 262, "thickness 0.1075 times the radius", 14, "middle", bold=True)
    s.text(cx, 284, "The line touches the edge at five places. Thinner, it does not fit.", 13,
           "middle", SOFT)
    return s


def heated_bars(factor: float, cycles: int) -> list:
    """The plastic stretch of the second of the two bars of the guide after each cycle, in kN of
    elastic force: equal bars, yield at 10, load 9 and heating 12 times ``factor``."""
    plastic, out = [0.0, 0.0], [0.0]
    for _ in range(cycles):
        for heat in (0.0, 12 * factor):
            trial = [plastic[0] + heat, plastic[1]]

            def force(u):
                return [max(-10.0, min(10.0, u - e)) for e in trial]
            a, b = -100.0, 200.0
            for _ in range(80):
                m = (a + b) / 2
                a, b = (m, b) if sum(force(m)) < 9 * factor else (a, m)
            plastic = [p + (m - e) - n for p, e, n in zip(plastic, trial, force(m))]
        out.append(plastic[1])
    return out


def ratchet() -> Svg:
    s = Svg(334, "The length of two bars, heated again and again, at two load levels")
    s.text(8, 18, "Lasting stretch (in units of the elastic one)", 14, bold=True)
    px, py = axes(s, (46, 424, 34, 256), [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4], str, str)
    for factor, colour in ((1.2, BLUE), (1.5, ORANGE)):
        steps = [v / 10 for v in heated_bars(factor, 6)]
        pts = [(px(0), py(steps[0]))]
        for i, v in enumerate(steps[1:], 1):
            pts += [(px(i - 0.4), pts[-1][1]), (px(i), py(v))]
        s.path(pts, colour, 3)
    s.text(px(6), py(1.3), "1.5 times the loads: it never stops", 14, "end", bold=True)
    s.text(px(6), py(0.68), "1.2 times the loads: it settles", 14, "end", bold=True)
    s.text(235, 294, "days (one heating and cooling each)", 13, "middle", SOFT)
    s.text(8, 324, "Calculated for the two bars of the example.", 13, fill=SOFT)
    return s


def hole() -> Svg:
    s = Svg(318, "A plate with a hole, pulled in two directions: together, and one against "
                 "the other")
    for x0, down, title, top, colour in ((112, True, "both pull", "200", BLUE),
                                         (332, False, "one pulls, one pushes", "400", ORANGE)):
        cy = 158
        s.text(x0, 20, title, 15, "middle", bold=True)
        s.rect(x0 - 56, cy - 56, 112, 112, PALE, INK, 2, 2)
        s.dot(x0, cy, 20, "#ffffff", INK)
        for side in (-1, 1):
            s.line(x0 + 62 * side, cy, x0 + 98 * side, cy, INK, 2.5, arrow=True)
            a, b = (62, 98) if down else (98, 62)
            s.line(x0, cy + a * side, x0, cy + b * side, INK, 2.5, arrow=True)
            s.dot(x0, cy + 20 * side, 6, colour)
        s.text(x0, 288, f"{top} N/mm²", 17, "middle", bold=True)
    s.text(220, 311, "The largest stress at the edge of the hole, for 100 N/mm² each way.", 13,
           "middle", SOFT)
    return s


def rainflow() -> Svg:
    s = Svg(312, "A history of stress, and the two cycles in it")
    s.text(8, 18, "Stress (N/mm²)", 14, bold=True)
    x, y0, k = (56, 126, 196, 266, 336), 252, 2.05
    for v in (0, 20, 80, 100):
        s.line(46, y0 - k * v, 346, y0 - k * v, GRID, 1)
        s.text(38, y0 - k * v + 5, str(v), 13, "end", SOFT)
    pts = [(a, y0 - k * v) for a, v in zip(x, (0, 100, 20, 80, 0))]
    s.path(pts, INK, 3)
    s.path(pts[2:4], ORANGE, 5)
    s.line(364, y0, 364, y0 - k * 100, BLUE, 2.5, arrow=True)
    s.text(372, y0 - k * 50 + 5, "100: large", 14, bold=True)
    s.line(232, y0 - k * 20, 232, y0 - k * 78, ORANGE, 2.5, arrow=True)
    s.text(240, y0 - k * 22, "60: small", 14, bold=True)
    s.text(196, 280, "time", 13, "middle", SOFT)
    s.text(8, 304, "The small cycle is taken out. What is left is the large one.", 13, fill=SOFT)
    return s


def crack() -> Svg:
    s = Svg(330, "The size of the crack against the number of loads")
    s.text(8, 18, "Size of the crack (mm)", 14, bold=True)
    px, py = axes(s, (46, 424, 34, 256), [0, 1000, 2000, 3000, 4000], [0, 0.5, 1, 1.5, 2, 2.5, 3],
                  str, lambda v: num(v, 1))
    rate = 1e-11 * 950**3 * math.pi**1.5 / 2            # 1/√a falls by this with each load

    def size(n):
        return 1000 / (100 - rate * n)**2
    s.path([(px(n), py(size(n))) for n in range(0, 3352, 10)] + [(px(3351), py(2.5))], BLUE, 3)
    s.line(px(0), py(2.5), px(4000), py(2.5), ORANGE, 2, "6 4")
    s.text(px(0) + 6, py(2.5) - 7, "dangerous", 13)
    s.line(px(3351), py(2.5), px(3351), py(0), INK, 1.5, "3 3")
    s.dot(px(3351), py(2.5), 6, INK)
    s.text(px(3300), py(0.12), "3351 loads", 14, "end", bold=True)
    s.text(235, 294, "number of loads", 13, "middle", SOFT)
    s.text(8, 322, "Most of the life passes while the crack is still small.", 13, fill=SOFT)
    return s


def box_shaking(hertz: float) -> float:
    """The shaking (m/s²) of the small box on the pump of the guide: two masses, by hand."""
    w = 2 * math.pi * hertz
    link = 147e3 + 8j * w                                # the bracket: spring and damper
    a, b = 3e6 + 12000j * w + link - 1200 * w * w, link - 4 * w * w
    return w * w * abs(0.02 * w * w * link / (a * b - link * link))


def narrow_peak() -> Svg:
    s = Svg(330, "The shaking of the box, calculated at every whole number of turns, and in truth")
    s.text(8, 18, "Shaking of the box (m/s²)", 14, bold=True)
    px, py = axes(s, (46, 424, 34, 256), [26, 28, 30, 32, 34, 36], [0, 20, 40, 60, 80],
                  str, str)
    s.path([(px(26 + i / 100), py(box_shaking(26 + i / 100))) for i in range(1001)], BLUE, 2.5)
    for f in range(26, 37):
        s.dot(px(f), py(box_shaking(f)), 6, INK)
    s.text(px(30.9), py(62), "the true peak", 14, bold=True)
    s.text(px(31.5), py(22), "calculated points", 14)
    s.text(235, 294, "turns per second (Hz)", 13, "middle", SOFT)
    s.text(8, 322, "The peak stands between two calculated points.", 13, fill=SOFT)
    return s


def campbell() -> Svg:
    s = Svg(338, "A disc that tilts on its spinning shaft, and its whirl frequencies")
    s.text(8, 18, "Whirl frequency (rad/s)", 14, bold=True)
    px, py = axes(s, (46, 424, 34, 262), [0, 50, 100, 150, 200, 250], [0, 100, 200, 300, 400, 500],
                  str, str)

    def whirl(speed, way):                               # w² − way · 2 speed w − 30000 = 0
        return way * speed + math.sqrt(speed**2 + 30000)
    for way, colour in ((1, ORANGE), (-1, BLUE)):
        s.path([(px(v), py(whirl(v, way))) for v in range(0, 251 if way < 0 else 191)], colour, 3)
    s.line(px(0), py(0), px(250), py(250), INK, 2, "6 4")
    s.dot(px(100), py(100), 7, INK)
    s.text(px(86), py(34), "critical: 100", 14, bold=True)
    s.text(px(92), py(390), "with the rotation", 14, "end")
    s.text(px(250), py(108), "against it", 14, "end")
    s.text(px(250), py(262), "frequency = speed", 13, "end", SOFT)
    s.text(px(3), py(104), "173 at rest", 13)
    s.text(235, 300, "speed of the shaft (rad/s)", 13, "middle", SOFT)
    s.text(8, 330, "Critical is where a curve meets the dashed line.", 13, fill=SOFT)
    return s


def four_bar() -> Svg:
    s = Svg(316, "A four-bar linkage, and the path of the middle of its rod")
    k, x0, y0 = 46, 62, 244

    def at(p):
        return x0 + k * p[0], y0 - k * p[1]

    def pins(angle):
        b = (math.cos(angle), math.sin(angle))
        d = math.dist(b, (7, 0))
        h = math.sqrt(25 - d * d / 4)
        mid = ((b[0] + 7) / 2, b[1] / 2)
        return b, (mid[0] + h * b[1] / d, mid[1] + h * (7 - b[0]) / d)

    def middle(angle):
        b, c = pins(angle)
        return (b[0] + c[0]) / 2, (b[1] + c[1]) / 2
    s.path([at(middle(math.radians(a))) for a in range(0, 361, 3)], ORANGE, 2.5)
    s.path([at((math.cos(math.radians(a)), math.sin(math.radians(a)))) for a in range(0, 361, 6)],
           GRID, 1.5)
    for angle, colour, width in ((math.radians(200), GRID, 4), (math.radians(60), BLUE, 6)):
        b, c = pins(angle)
        s.path([at((0, 0)), at(b), at(c), at((7, 0))], colour, width)
    b, c = pins(math.radians(60))
    for p in ((0, 0), b, c, (7, 0)):
        s.dot(*at(p), 7, INK)
    s.dot(*at(middle(math.radians(60))), 6, ORANGE)
    x, y = at(b)
    s.text(x - 14, y - 12, "crank 1", 14, "end")
    x, y = at(c)
    s.text(x + 12, y - 8, "transmission angle", 14, bold=True)
    s.text(*at((5.95, 2.1)), "lever 5", 14)
    s.text(at((1.9, 0))[0], at((0, 3.25))[1], "rod 5", 14, "end")
    s.text(x0 + 3.5 * k, y0 + 24, "7", 14, "middle")
    s.text(8, 308, "Orange: the path of the middle of the rod in one turn.", 13, fill=SOFT)
    return s


def pin_force() -> Svg:
    s = Svg(338, "The force in the crank pin of a compressor, and the calculated points")
    s.text(8, 18, "Force in the crank pin (N)", 14, bold=True)
    px, py = axes(s, (52, 424, 34, 262), [280, 300, 320, 340, 360], [0, 500, 1000, 1500, 2000, 2500],
                  lambda v: f"{v}°", str)
    # examples/python/linkage_forces.py at 1400 rpm: every 5 degrees, and between two of them
    steps = ((280, 514), (285, 575), (290, 635), (295, 757), (300, 879), (305, 1000), (310, 1177),
             (315, 1353), (320, 1606), (325, 1666), (330, 1614), (335, 1564), (340, 1517),
             (345, 1506), (350, 1498), (355, 1493), (360, 1492))
    peak = (322.5, 2131)
    s.path([(px(a), py(f)) for a, f in sorted((*steps, peak))], BLUE, 2.5)
    s.line(px(280), py(2000), px(360), py(2000), ORANGE, 2, "6 4")
    s.text(px(281), py(2000) - 7, "what the pin can bear", 13)
    for a, f in steps:
        s.dot(px(a), py(f), 5, INK)
    s.dot(px(peak[0]), py(peak[1]), 6, ORANGE)
    s.text(px(325), py(2180), "2131 N at 322.5°", 14, bold=True)
    s.text(px(329), py(1700), "calculated every 5°", 14)
    s.text(238, 300, "angle of the crank", 13, "middle", SOFT)
    s.text(8, 330, "All calculated points are below the limit. The force is not.", 13, fill=SOFT)
    return s


def straight_line() -> Svg:
    s = Svg(462, "A four-bar linkage that draws a nearly straight line, and its error")
    k, x0, y0 = 46, 120, 236

    def at(p):
        return x0 + k * p[0], y0 - k * p[1]

    def pins(degrees):                                   # crank 1, pivots 2 apart, rod = lever = 2.5
        b = (math.cos(math.radians(degrees)), math.sin(math.radians(degrees)))
        d = math.dist(b, (2, 0))
        h = math.sqrt(2.5**2 - d * d / 4)
        c = ((b[0] + 2) / 2 + h * b[1] / d, b[1] / 2 + h * (2 - b[0]) / d)
        return b, c, (2 * c[0] - b[0], 2 * c[1] - b[1])
    s.path([at(pins(a)[2]) for a in range(0, 361, 3)], ORANGE, 2.5)
    b, c, p = pins(140)
    s.path([at((0, 0)), at(b), at(p)], BLUE, 5)
    s.path([at(c), at((2, 0))], BLUE, 5)
    for q in ((0, 0), (2, 0), b, c):
        s.dot(*at(q), 6, INK)
    s.dot(*at(p), 7, ORANGE)
    s.text(at(p)[0] + 8, at(p)[1] + 24, "the drawing point", 14, bold=True)
    s.text(*at((2.3, -0.1)), "fixed pivots", 13, fill=SOFT)
    s.text(8, 290, "Height above the line", 14, bold=True)
    px, py = axes(s, (62, 424, 304, 392), [90, 135, 180, 225, 270], [0, 0.005, 0.01],
                  lambda v: f"{v}°", lambda v: num(v, 3))
    s.path([(px(a), py(pins(a)[2][1] - 4)) for a in range(90, 271, 2)], ORANGE, 2.5)
    for a in (90, 180, 270):
        s.dot(px(a), py(0), 6, INK)
    s.text(243, 430, "angle of the crank", 13, "middle", SOFT)
    s.text(8, 454, "Exact at three angles, and not between them.", 13, fill=SOFT)
    return s


def section(words: str) -> str:
    """The number of the section of the guide whose title holds ``words``."""
    for line in (HERE.parent / "mechanics.md").read_text(encoding="utf-8").splitlines():
        if line.startswith("## ") and words in line and line.split()[1].isdigit():
            return line.split()[1]
    raise SystemExit(f"figures: no section with '{words}' in its title")


def chooser() -> Svg:
    rows = (("I have a formula and ranges", "englib.proved", "A first proof"),
            ("A shaft, a gear seat", "shaft-strength", "gearbox shaft"),
            ("Stresses from finite elements", "stress-field", "Stresses from"),
            ("Do the parts fit? Do the bolts hold?", "fit, bolts", "Fits and bolts"),
            ("How long does it live?", "fatigue-history, crack-growth", "Loads that repeat"),
            ("Will it slip? Is the part held?", "friction-contact", "A ladder"),
            ("Loads or heat that come and go", "shakedown", "Loads that come"),
            ("Will it shake?", "englib.frequencies", "Several masses"),
            ("At which speeds does a shaft shake?", "critical-speeds", "shaft that spins"),
            ("Where does it move, over time?", "englib.ivp", "A pendulum"),
            ("Does the mechanism turn?", "linkage", "mechanism that turns"),
            ("What must its pins bear?", "linkage-forces", "Forces in the pins"),
            ("How good is my mesh?", "energy error of the result", "finite element model"),
            ("I have a few real tests", "englib.few_tests", "few real tests"))
    s = Svg(50 * len(rows) + 28, "Your question, the check, and the section that explains it")
    s.text(8, 18, "Your question", 14, bold=True)
    s.text(432, 18, "section", 14, "end", bold=True)
    for i, (question, check, title) in enumerate(rows):
        y = 28 + 50 * i
        s.rect(4, y, 432, 44, PALE if i % 2 == 0 else "#ffffff", GRID, 1, 5)
        s.text(14, y + 18, question, 14, bold=True)
        s.text(14, y + 36, check, 13, mono=True, fill=SOFT)
        s.text(424, y + 28, section(title), 16, "end", bold=True)
    return s


def workflow() -> Svg:
    s = Svg(330, "Proofs in the daily work of an office")
    rows = (("1  Calculate", "as you do today"),
            ("2  Write the claim", "ranges and limits, beside the calculation"),
            ("3  Run it", "it stops if a claim is not proved"),
            ("4  Keep the report", "what was proved, and what was assumed"))
    for i, r in enumerate(rows):
        s.box(84, 8 + 80 * i, 348, 56, r, PALE if i == 2 else "#ffffff", BLUE if i == 2 else INK,
              size=15)
        if i:
            s.line(258, 8 + 80 * i - 24, 258, 8 + 80 * i - 2, arrow=True)
    s.path([(84, 196), (30, 196), (30, 36)], ORANGE, 2, dash="6 4")
    s.line(30, 36, 82, 36, ORANGE, 2, "6 4", True)
    s.text(8, 216, "a part", 13)
    s.text(8, 233, "changes", 13)
    return s


FIGURES = {"corner-or-peak": corner_or_peak, "claims": claims, "pipeline": pipeline, "rod": rod,
           "shaft": shaft, "fits": fits, "three-masses": three_masses, "tube": tube,
           "two-guesses": two_guesses, "ladder": ladder,
           "fixture": fixture, "arch": arch, "ratchet": ratchet,
           "hole": hole, "chooser": chooser, "rainflow": rainflow, "crack": crack,
           "narrow-peak": narrow_peak, "campbell": campbell, "four-bar": four_bar,
           "pin-force": pin_force, "straight-line": straight_line,
           "spring-law": spring_law, "workflow": workflow}


if __name__ == "__main__":
    sys.exit(write(FIGURES, HERE))

#!/usr/bin/env python3
"""Draw the figures of docs/civil-engineering.md as SVG files beside this script.

    python3 docs/civil-guide/figures.py            # write them
    python3 docs/civil-guide/figures.py --check    # exit status 1 if one is out of date

The numbers are those of the guide's examples: forces and flows are computed here with englib_cert,
the others are the guide's checked output. Standard library only.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1] / "python")]

from englib_cert import (PipeNetwork, pipe_network_certificate, solve_exact,  # noqa: E402
                         warren_truss)
from guide_svg import (BLUE, GRID, INK, ORANGE, PALE, SOFT, WARM, Svg, num,  # noqa: E402
                       write)

#: The floor beam: section modulus (m³), greatest stress (Pa).
MODULUS, LIMIT = 557e-6, 235e6


def ground(s: Svg, x0: float, x1: float, y: float) -> None:
    """A line with short strokes under it."""
    s.line(x0, y, x1, y, INK, 2)
    x = x0 + 4
    while x < x1:
        s.line(x, y, x - 6, y + 7, SOFT, 1)
        x += 11


def pin(s: Svg, x: float, y: float, roller: bool = False) -> None:
    """A support below the point ``(x, y)``."""
    s.path([(x, y), (x - 9, y + 14), (x + 9, y + 14)], INK, 1.5, "#ffffff", close=True)
    if roller:
        s.dot(x - 5, y + 18, 3, "#ffffff", INK)
        s.dot(x + 5, y + 18, 3, "#ffffff", INK)


def hall() -> Svg:
    s = Svg(404, "The hall, and the section that checks each part")
    ground(s, 4, 436, 300)
    # roof truss
    top, bottom = [(75 + 58 * i, 38) for i in range(5)], [(46 + 58 * i, 74) for i in range(6)]
    s.path(top, INK, 2.5)
    s.path(bottom, INK, 2.5)
    for i, p in enumerate(top):
        s.path([bottom[i], p, bottom[i + 1]], INK, 1.5)
    # columns, floor, footings
    for x in (50, 332):
        s.line(x, 74, x, 300, INK, 5)
        s.rect(x - 22, 300, 44, 16, PALE, INK, r=0)
    s.line(50, 186, 332, 186, INK, 5)
    for x in range(66, 330, 24):
        s.line(x, 160, x, 180, BLUE, 1.5, arrow=True)
    # retaining wall
    s.path([(392, 300), (398, 214), (410, 214), (416, 300)], INK, 2, PALE, close=True)
    s.line(410, 226, 436, 226, INK, 2)
    marks = ((190, 208, "2", "floor beam"), (68, 246, "17", "column"),
             (190, 98, "18", "roof truss"), (190, 258, "19", "whole frame"),
             (64, 334, "21", "footing"), (392, 200, "21", "wall"))
    for x, y, n, t in marks:
        s.dot(x, y, 11, BLUE)
        s.text(x, y + 5, n, 14, "middle", "#ffffff", bold=True)
        if t == "wall":
            s.text(x - 8, y - 16, t, 14, "middle")
        else:
            s.text(x + 17, y + 5, t, 14)
    s.text(8, 372, "The numbers are the sections of this guide.", 14)
    s.text(8, 392, "All data are invented.", 14, fill=SOFT)
    return s


def points_or_all() -> Svg:
    """The floor beam's loads and spans: a few cases, or every case."""
    s = Svg(356, "A few cases, or every load and span in the ranges")
    x0, x1, y0, y1 = 62, 424, 34, 268
    px = lambda span: x0 + (x1 - x0) * (span - 5.6) / 1.2      # noqa: E731
    py = lambda w: y1 - (y1 - y0) * (w - 18) / 10              # noqa: E731
    s.text(8, 18, "Load (kN/m)", 14, bold=True)
    for w in (18, 20, 22, 24, 26, 28):
        s.line(x0, py(w), x1, py(w), GRID, 1)
        s.text(x0 - 8, py(w) + 5, str(w), 13, "end", SOFT)
    limit = [(span / 1000, 8 * LIMIT * MODULUS / (span / 1000) ** 2 / 1000)
             for span in range(5600, 6801, 10)]
    over = [(px(a), py(w)) for a, w in limit if w <= 28]
    s.path(over + [(x1, y0), (over[0][0], y0)], "none", 0, "url(#h)", close=True)
    s.path(over, ORANGE, 2.5)
    s.rect(px(5.8), py(25), px(6.2) - px(5.8), py(20) - py(25), PALE, BLUE, 2.5, 0)
    for span in (5.8, 6.0, 6.2):
        for w in (20, 22.5, 25):
            s.dot(px(span), py(w), 4, INK)
    s.rect(px(6.42), py(27.4), 106, 24, "#ffffff", ORANGE, 1, 3)
    s.text(px(6.42) + 53, py(27.4) + 17, "stress too high", 13, "middle")
    s.text(px(6.0), py(21.1) + 5, "all proved", 14, "middle", bold=True)
    for span in (5.6, 5.8, 6.0, 6.2, 6.4, 6.6, 6.8):
        s.text(px(span), y1 + 18, num(span, 1), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "span (m)", 13, "middle", SOFT)
    s.dot(14, 331, 4, INK)
    s.text(24, 336, "nine cases, calculated one by one", 13)
    s.rect(248, 324, 18, 14, PALE, BLUE, 2, 0)
    s.text(272, 336, "all cases, one proof", 13)
    return s


def claims() -> Svg:
    s = Svg(344, "What is proved, and what stays the engineer's task")
    rows = (("The calculation", "limits hold for every value in the ranges", "PROVED", True),
            ("The result of your program", "it solves the equations of the model", "PROVED", True),
            ("The model", "loads, supports, material: do they fit?", "YOUR TASK", False),
            ("The real structure", "design code, drawings, site, inspection", "YOUR TASK", False))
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
    s.box(40, 8, 360, 62, ["Your calculation", "Python, a spreadsheet, a finite element program"],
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


def buckling() -> Svg:
    s = Svg(350, "A column buckles when its load reaches the Euler load")
    # the column
    ground(s, 14, 116, 300)
    s.line(64, 72, 64, 286, SOFT, 1.5, "5 4")
    bent = [(64 + 26 * math.sin(math.pi * t / 30), 286 - 214 * t / 30) for t in range(31)]
    s.path(bent, BLUE, 4)
    pin(s, 64, 286)
    s.dot(64, 72, 5, INK)
    s.line(64, 26, 64, 64, INK, 2.5, arrow=True)
    s.text(76, 42, "P", 16, bold=True)
    s.text(12, 336, "bent shape", 13)
    # the curve
    x0, x1, y0, y1 = 190, 428, 34, 282
    px = lambda h: x0 + (x1 - x0) * (h - 2.5) / 2.5      # noqa: E731
    py = lambda q: y1 - (y1 - y0) * q / 6.5              # noqa: E731
    euler = lambda h: 3.14159 ** 2 * 210e9 * 2003e-8 / h ** 2 / 1e6      # noqa: E731
    s.text(152, 18, "load (MN)", 14, bold=True)
    for v in (0, 2, 4, 6):
        s.line(x0, py(v), x1, py(v), GRID, 1)
        s.text(x0 - 8, py(v) + 5, str(v), 13, "end", SOFT)
    hs = [2.55 + i / 40 for i in range(99)]
    s.path([(px(h), py(euler(h))) for h in hs], ORANGE, 2.5)
    s.path([(px(h), py(euler(h) / 2.5)) for h in hs], ORANGE, 2, dash="6 4")
    s.rect(px(3), py(1.2), px(3.5) - px(3), py(1.0) - py(1.2), BLUE, BLUE, 1, 0)
    s.text(px(3.34), py(4.15), "buckling load", 13)
    s.text(px(3.62), py(1.62) - 2, "divided by 2.5", 13)
    s.text(px(3.0), py(0.35) + 4, "our loads and heights", 13, bold=True)
    for h in (2.5, 3, 3.5, 4, 4.5, 5):
        s.text(px(h), y1 + 18, f"{h:g}", 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "height (m)", 13, "middle", SOFT)
    return s


def truss() -> Svg:
    s = Svg(292, "Forces in the roof truss: pushed members may buckle")
    problem = warren_truss(4, load=-50_000)
    density, _ = solve_exact(problem)
    at = [(28 + 48 * float(x), 156 - 78 * float(y)) for x, y in problem.coords]
    for x, y in at[5:]:
        s.line(x, 24, x, 66, INK, 2, arrow=True)
    s.text(76 + 10, 38, "50 kN", 13)
    pin(s, *at[0])
    pin(s, *at[4], True)
    for (u, v), q in zip(problem.elements, density):
        a, b = problem.coords[u], problem.coords[v]
        force = float(q) * math.dist([float(c) for c in a], [float(c) for c in b]) / 1000
        width = 1.5 + abs(force) / 30
        if abs(force) < 1:
            s.line(*at[u], *at[v], SOFT, 1.5, "3 4")
        else:
            s.line(*at[u], *at[v], BLUE if force > 0 else ORANGE, width)
        x, y = (at[u][0] + at[v][0]) / 2, (at[u][1] + at[v][1]) / 2
        if y > 150 or y < 80:
            s.text(x, y + (21 if y > 150 else -8), num(abs(force), 0), 13, "middle")
    for x, y in at:
        s.dot(x, y, 4, "#ffffff", INK)
    s.line(14, 214, 44, 214, BLUE, 5)
    s.text(52, 219, "pulled (kN)", 13)
    s.line(156, 214, 186, 214, ORANGE, 5)
    s.text(194, 219, "pushed (kN)", 13)
    s.line(298, 214, 328, 214, SOFT, 1.5, "3 4")
    s.text(336, 219, "no force", 13)
    s.text(14, 250, "A pulled member must not be stretched too much.", 13)
    s.text(14, 270, "A pushed member must also not bend out (buckle).", 13)
    return s


def mechanism() -> Svg:
    s = Svg(226, "Four bars fold, one more bar makes them stiff")
    for x, title in ((30, "4 bars: it folds"), (260, "5 bars: it holds")):
        s.text(x + 65, 18, title, 14, "middle", bold=True)
        ground(s, x - 16, x + 148, 186)
    sq = [(30, 172), (30, 50), (152, 50), (152, 172)]
    s.path(sq, SOFT, 1.5, dash="5 4", close=True)
    lean = [(30, 172), (66, 56), (188, 56), (152, 172)]
    s.path(lean, ORANGE, 4, close=True)
    s.line(2, 40, 44, 40, INK, 2, arrow=True)
    sq = [(260, 172), (260, 50), (382, 50), (382, 172)]
    s.path(sq, BLUE, 4, close=True)
    s.line(260, 172, 382, 50, BLUE, 4)
    s.line(218, 40, 256, 40, INK, 2, arrow=True)
    for x, y in lean + sq:
        s.dot(x, y, 5, "#ffffff", INK)
    for x in (30, 260):
        pin(s, x, 172)
        pin(s, x + 122, 172, True)
    s.text(220, 220, "All joints are pins: the bars can turn there.", 13, "middle", SOFT)
    return s


def collapse() -> Svg:
    s = Svg(386, "The collapse load is caught between two numbers")
    ground(s, 60, 118, 214)
    ground(s, 322, 380, 214)
    frame = [(90, 214), (90, 74), (220, 74), (350, 74), (350, 214)]
    s.path(frame, SOFT, 1.5, dash="5 4")
    # the mechanism that frame_collapse finds: the beam folds, the columns stay
    moved = [(90, 214), (90, 74), (220, 130), (350, 74), (350, 214)]
    s.path(moved, BLUE, 4)
    for x, y in ((90, 82), (220, 130), (350, 82)):
        s.dot(x, y, 7, "#ffffff", ORANGE)
    s.line(30, 74, 82, 74, INK, 2.5, arrow=True)
    s.text(30, 62, "wind 20 kN", 13)
    s.line(220, 24, 220, 66, INK, 2.5, arrow=True)
    s.text(230, 40, "floor 80 kN", 13)
    s.dot(120, 172, 7, "#ffffff", ORANGE)
    s.text(134, 177, "plastic hinge: the member", 13)
    s.text(134, 194, "bends there and still holds", 13)
    # the load factor
    x0, x1, y = 40, 410, 302
    px = lambda f: x0 + (x1 - x0) * f / 2.5      # noqa: E731
    s.text(8, 252, "How many times the loads?", 14, bold=True)
    s.rect(px(0), y - 14, px(1.9946) - px(0), 28, PALE, BLUE, 2, 0)
    s.rect(px(1.9947), y - 14, px(2.5) - px(1.9947), 28, "url(#h)", ORANGE, 2, 0)
    s.text(px(1.0) - 40, y + 5, "it holds", 14, "middle")
    s.rect(px(2.25) - 34, y - 9, 68, 18, "#ffffff", r=2)
    s.text(px(2.25), y + 5, "it falls", 14, "middle")
    s.line(px(1.5), y - 26, px(1.5), y + 20, INK, 2)
    s.text(px(1.5), y - 32, "we need 1.5", 13, "middle")
    for f in (0, 1, 1.5):
        s.text(px(f), y + 34, f"{f:g}", 13, "middle", SOFT)
    s.text(px(1.9947), y + 34, "1.995", 13, "middle", bold=True)
    s.text(8, 368, "Both sides are proved. They meet to four digits.", 13, fill=SOFT)
    return s


def concrete() -> Svg:
    s = Svg(292, "Forces in a reinforced concrete section in bending")
    s.text(90, 18, "section", 14, "middle", bold=True)
    s.rect(36, 34, 108, 182, "#ffffff", INK, 2, 0)
    s.rect(36, 34, 108, 44, "url(#h)", ORANGE, 1.5, 0)
    for x in (56, 90, 124):
        s.dot(x, 192, 7, BLUE)
    s.text(90, 238, "300 mm wide", 13, "middle")
    s.text(90, 256, "bars 450 mm deep", 13, "middle")
    s.text(306, 18, "forces", 14, "middle", bold=True)
    s.line(230, 34, 230, 216, INK, 2)
    s.rect(230, 34, 56, 44, "url(#h)", ORANGE, 1.5, 0)
    s.line(400, 56, 290, 56, ORANGE, 2.5, arrow=True)
    s.text(300, 44, "concrete, pushed", 13)
    s.line(230, 192, 346, 192, BLUE, 2.5, arrow=True)
    s.text(238, 182, "steel, pulled", 13)
    s.line(370, 66, 370, 186, SOFT, 1.5, arrow=True)
    s.line(370, 186, 370, 66, SOFT, 1.5, arrow=True)
    s.text(378, 130, "lever", 13)
    s.text(378, 147, "arm", 13)
    s.text(8, 284, "The two forces are equal. Force times lever arm is the moment.", 13, fill=SOFT)
    return s


def footing() -> Svg:
    s = Svg(300, "A load with a moment presses more on one side of the footing")
    s.line(220, 18, 220, 62, INK, 3, arrow=True)
    s.text(232, 36, "load 600 kN", 14)
    s.path([(176 + 22 * math.cos(a / 10), 50 + 22 * math.sin(a / 10)) for a in range(-28, 6)],
           INK, 2)
    s.line(196, 58, 193, 63, INK, 2, arrow=True)
    s.text(20, 44, "moment 100 kNm", 14)
    s.rect(206, 66, 28, 46, PALE, INK, 2, 0)
    s.rect(120, 112, 200, 26, PALE, INK, 2, 0)
    ground(s, 4, 116, 112)
    ground(s, 324, 436, 112)
    # pressures 75 to 225 kPa
    left, right = 75 / 3, 225 / 3
    s.path([(120, 142), (320, 142), (320, 142 + right), (120, 142 + left)], BLUE, 2, "#ffffff",
           close=True)
    for i in range(9):
        x = 128 + 23 * i
        s.line(x, 142 + left + (right - left) * (x - 120) / 200 - 2, x, 146, BLUE, 1.5, arrow=True)
    s.text(110, 164, "75 kPa", 14, "end")
    s.text(330, 212, "225 kPa", 14, bold=True)
    s.line(320, 142 + 250 / 3, 430, 142 + 250 / 3, ORANGE, 2, "6 4")
    s.text(330, 246, "limit 250 kPa", 13)
    s.text(8, 262, "The soil only pushes back. If the moment is too", 13, fill=SOFT)
    s.text(8, 280, "large, one side of the footing lifts off.", 13, fill=SOFT)
    return s


def wall() -> Svg:
    s = Svg(306, "The soil pushes the wall, the weight holds it")
    s.rect(236, 40, 196, 176, "url(#h)", "none", 0, 0)
    s.path([(146, 216), (180, 40), (236, 40), (236, 216)], INK, 2, "#ffffff", close=True)
    ground(s, 20, 432, 216)
    s.line(236, 40, 432, 40, INK, 2)
    s.rect(240, 148, 100, 18, "#ffffff", r=2)
    s.line(334, 157, 240, 157, ORANGE, 2.5, arrow=True)
    s.rect(256, 98, 164, 40, "#ffffff", r=3)
    s.text(262, 114, "soil: 27 kN", 14, bold=True)
    s.text(262, 131, "at a third of the height", 13)
    s.line(206, 84, 206, 190, INK, 2.5, arrow=True)
    s.text(160, 92, "weight", 14, "end", bold=True)
    s.text(160, 109, "120 kN", 13, "end")
    s.line(150, 234, 232, 234, BLUE, 2.5, arrow=True)
    s.text(190, 258, "friction holds up to 60 kN", 14, "middle")
    s.dot(146, 216, 6, ORANGE)
    s.text(134, 206, "it would tip", 13, "end")
    s.text(134, 190, "over here", 13, "end")
    s.text(8, 284, "Two questions: does it slide, does it tip over?", 13, fill=SOFT)
    return s


def sway() -> Svg:
    s = Svg(330, "How far each floor moves in the wind")
    moves, floors = (4.5, 8.0, 10.4), (214, 136, 58)
    ground(s, 60, 330, 292)
    xs = (100, 240)
    for x in xs:
        s.path([(x, 292)] + [(x, y) for y in floors], SOFT, 1.5, dash="5 4")
        s.path([(x, 292)] + [(x + 5 * m, y) for m, y in zip(moves, floors)], BLUE, 3)
    for i, (m, y) in enumerate(zip(moves, floors)):
        s.line(xs[0], y, xs[1], y, SOFT, 1.5, "5 4")
        s.line(xs[0] + 5 * m, y, xs[1] + 5 * m, y, BLUE, 5)
        s.line(44, y, 92, y, INK, 2.5, arrow=True)
        s.text(8, y - 10, f"{(30, 45, 60)[i]} kN", 13)
        s.text((xs[0] + xs[1]) / 2 + 5 * m, y + 24, f"{num(m, 1)} mm", 14, "middle", bold=True)
    s.line(xs[1] + 90, 34, xs[1] + 90, 292, ORANGE, 2, "6 4")
    s.text(xs[1] + 96, 24, "limit 18 mm", 13, "middle")
    s.text(8, 324, "The movements are drawn much larger than they are.", 13, fill=SOFT)
    return s


def water() -> Svg:
    s = Svg(330, "A water network with two loops: flows in litres per second")
    net = PipeNetwork(7, [(0, 1, F(400)), (1, 2, F(2600)), (2, 3, F(2600)), (1, 4, F(2600)),
                          (4, 3, F(2600)), (4, 5, F(5200)), (3, 6, F(5200)), (5, 6, F(5200))],
                      {0: F(60)}, [F(0)] + [F(x, 1000) for x in (5, 10, 10, 10, 8, 7)])
    cert = pipe_network_certificate(net)
    flows = [float(F(str(q))) * 1000 for q in cert["flows"]]
    at = [(40, 60), (150, 60), (150, 170), (280, 170), (280, 60), (400, 60), (400, 170)]
    s.rect(8, 28, 60, 40, PALE, BLUE, 2, 3)
    s.text(38, 20, "tank, 60 m", 13, "middle")
    for (u, v, _), q in zip(net.pipes, flows):
        (xa, ya), (xb, yb) = at[u], at[v]
        if q < 0:
            (xa, ya), (xb, yb) = (xb, yb), (xa, ya)
        s.line(xa, ya, xb, yb, BLUE, 1.5 + abs(q) / 9)
        xm, ym = (xa + xb) / 2, (ya + yb) / 2
        if ya == yb:
            s.text(xm + (12 if u == 0 else 0), ym - 9, num(abs(q), 1), 14, "middle", bold=True)
        else:
            s.text(xm + 9, ym + 5, num(abs(q), 1), 14, bold=True)
    for (x, y), d in zip(at[1:], (5, 10, 10, 10, 8, 7)):
        s.line(x, y, x - 24, y + 34, ORANGE, 2, arrow=True)
        s.text(x - 28, y + 48, str(d), 13, "middle")
        s.dot(x, y, 5, "#ffffff", INK)
    s.line(16, 250, 46, 250, BLUE, 4)
    s.text(54, 255, "flow in a pipe", 13)
    s.line(196, 244, 178, 262, ORANGE, 2, arrow=True)
    s.text(206, 255, "taken by users", 13)
    s.text(8, 290, "At each point: what comes in, goes out. Around", 13)
    s.text(8, 308, "each loop: the losses of head add up to zero.", 13)
    return s


def load_tests() -> Svg:
    """The error of the settlement model that three tests allow."""
    s = Svg(338, "What three load tests say about the error of a settlement model")
    tests, slope = ((200, 0.7), (400, 1.0), (600, 1.4)), 0.01
    x0, x1, y0, y1 = 52, 424, 40, 262
    px = lambda q: x0 + (x1 - x0) * (q - 100) / 500      # noqa: E731
    py = lambda v: y1 - (y1 - y0) * (v + 1) / 5          # noqa: E731
    loads = [100 + 2 * i for i in range(251)]
    high = [min(e + 0.5 + slope * abs(q - t) for t, e in tests) for q in loads]
    low = [max(e - 0.5 - slope * abs(q - t) for t, e in tests) for q in loads]
    s.text(8, 18, "Real settlement minus the model (mm)", 14, bold=True)
    for v in (-1, 0, 1, 2, 3, 4):
        s.line(x0, py(v), x1, py(v), GRID, 1)
        s.text(x0 - 8, py(v) + 5, num(v, 0), 13, "end", SOFT)
    s.path([(px(q), py(v)) for q, v in zip(loads, high)]
           + [(px(q), py(v)) for q, v in reversed(list(zip(loads, low)))], BLUE, 2, PALE,
           close=True)
    s.line(x0, py(3), x1, py(3), ORANGE, 2, "6 4")
    s.text(x0 + 4, py(3) - 7, "claim: at most 3 mm", 13)
    for i, (t, e) in enumerate(tests):
        s.line(px(t), py(e - 0.5), px(t), py(e + 0.5), INK, 2.5)
        s.dot(px(t), py(e), 5, INK)
        s.text(px(t) + (-9 if i == 2 else 9), py(e) + 16, f"test {i + 1}", 13,
               "end" if i == 2 else "start", bold=True)
    for q in range(100, 601, 100):
        s.text(px(q), y1 + 18, str(q), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "load on the footing (kN)", 13, "middle", SOFT)
    s.text(8, 326, "The real error is somewhere in the blue band.", 13, fill=SOFT)
    return s


def meshes() -> Svg:
    s = Svg(316, "Three meshes show how far the result still is from the exact one")
    for i, n in enumerate((3, 6, 12)):
        x, size = 14 + 146 * i, 108
        s.rect(x, 26, size, 54, "#ffffff", INK, 1.5, 0)
        for j in range(1, 2 * n):
            s.line(x + size * j / (2 * n), 26, x + size * j / (2 * n), 80, SOFT, 0.7)
        for j in range(1, n):
            s.line(x, 26 + 54 * j / n, x + size, 26 + 54 * j / n, SOFT, 0.7)
        s.text(x + size / 2, 18, ("coarse", "medium", "fine")[i], 14, "middle", bold=True)
    x = lambda i: 68 + 146 * i                       # noqa: E731
    y = lambda v: 250 - (v - 16.8) * 130             # noqa: E731
    s.line(20, y(17.5667), 430, y(17.5667), ORANGE, 2, "6 4")
    s.text(24, y(17.5667) - 8, "estimate of the exact value: 17.57 mm", 13)
    pts = [(x(i), y(v)) for i, v in enumerate((16.86, 17.38, 17.52))]
    s.path(pts, BLUE, 1.5)
    for (a, b), v in zip(pts, (16.86, 17.38, 17.52)):
        s.dot(a, b, 6, BLUE)
        s.text(a, b + 24, num(v), 14, "middle", bold=True)
    s.text(8, 304, "Deflection in mm. Each mesh has cells half as large as the last.", 13,
           fill=SOFT)
    return s


def chooser() -> Svg:
    rows = (("I have a formula and ranges", "englib.prove, englib.proved", 2),
            ("My program solved K u = f", "englib.solve", 13),
            ("My program gives stresses", "stress-field", 13),
            ("Many loads act together", "combinations", 14),
            ("Will it shake?", "englib.frequencies", 9),
            ("Will it buckle?", "englib.proved, englib.buckling", 17),
            ("A truss or a frame", "truss-design, frame-collapse", 18),
            ("Concrete, soil and walls", "concrete-section, footing", 20),
            ("Pipes and flows", "pipe-network", 22),
            ("I have a few real tests", "englib.few_tests", 23))
    s = Svg(50 * len(rows) + 28, "Your question, the check, and the section that explains it")
    s.text(8, 18, "Your question", 14, bold=True)
    s.text(432, 18, "section", 14, "end", bold=True)
    for i, (q, c, n) in enumerate(rows):
        y = 28 + 50 * i
        s.rect(4, y, 432, 44, PALE if i % 2 == 0 else "#ffffff", GRID, 1, 5)
        s.text(14, y + 18, q, 14, bold=True)
        s.text(14, y + 36, c, 13, mono=True, fill=SOFT)
        s.text(424, y + 28, str(n), 16, "end", bold=True)
    return s


def too_much_sag() -> Svg:
    """The deflection limit cuts the corner of the ranges."""
    s = Svg(356, "The claim on the deflection is false in one corner of the ranges")
    x0, x1, y0, y1 = 62, 424, 34, 268
    px = lambda span: x0 + (x1 - x0) * (span - 5.6) / 1.2      # noqa: E731
    py = lambda w: y1 - (y1 - y0) * (w - 18) / 10              # noqa: E731
    top = lambda span: 384 * 210e9 * 8356e-8 / (250 * 5 * span ** 3) / 1000      # noqa: E731
    s.text(8, 18, "Load (kN/m)", 14, bold=True)
    for w in (18, 20, 22, 24, 26, 28):
        s.line(x0, py(w), x1, py(w), GRID, 1)
        s.text(x0 - 8, py(w) + 5, str(w), 13, "end", SOFT)
    s.rect(px(5.8), py(25), px(6.2) - px(5.8), py(20) - py(25), PALE, BLUE, 2.5, 0)
    spans = [5.6 + i / 200 for i in range(241)]
    curve = [(px(a), py(top(a))) for a in spans if 18 <= top(a) <= 28]
    s.path(curve + [(curve[-1][0], y1), (x1, y1), (x1, y0), (curve[0][0], y0)], "none", 0,
           "url(#h)", close=True)
    s.path(curve, ORANGE, 2.5)
    s.rect(px(5.8), py(25), px(6.2) - px(5.8), py(20) - py(25), "none", BLUE, 2.5, 0)
    s.line(px(5.8), py(22.61), px(6.2), py(22.61), INK, 2, "6 4")
    s.dot(px(6.2), py(25), 7, INK)
    s.rect(px(6.24), py(25.5), 122, 40, "#ffffff", ORANGE, 1, 3)
    s.text(px(6.24) + 8, py(25.5) + 17, "worst case:", 13, bold=True)
    s.text(px(6.24) + 8, py(25.5) + 33, "25 kN/m, 6.2 m", 13)
    s.rect(px(6.42), py(21.4), 102, 24, "#ffffff", ORANGE, 1, 3)
    s.text(px(6.42) + 51, py(21.4) + 17, "sags too much", 13, "middle")
    s.text(px(5.82), py(21.1) + 5, "fine below 22.6", 13)
    for span in (5.6, 5.8, 6.0, 6.2, 6.4, 6.6, 6.8):
        s.text(px(span), y1 + 18, num(span, 1), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "span (m)", 13, "middle", SOFT)
    s.text(8, 336, "The dashed line is the proposed fix: no load above 22.61 kN/m.", 13, fill=SOFT)
    return s


def combinations() -> Svg:
    """The worst combination at the foot of the column, load by load."""
    s = Svg(322, "Each load adds its worst part to the moment at the foot of the column")
    parts = (("own weight", 1.35, 35), ("people", 1.5, 30), ("wind", 1.5, 55), ("snow", 1.5, 10))
    x0, x1 = 112, 424
    px = lambda m: x0 + (x1 - x0) * m / 210      # noqa: E731
    s.text(8, 18, "Worst moment at the foot (kNm)", 14, bold=True)
    total = 0.0
    for i, (name, factor, m) in enumerate(parts):
        y = 34 + 42 * i
        s.text(x0 - 10, y + 20, name, 14, "end")
        s.rect(px(total), y, px(total + factor * m) - px(total), 28, PALE, BLUE, 2, 0)
        label = f"{factor:g} × {m}"
        wide = factor * m > 40
        s.text((px(total) + px(total + factor * m)) / 2 if wide else px(total) - 26, y + 19,
               label, 13, "middle" if wide else "end")
        total += factor * m
        if i < 3:
            s.line(px(total), y + 28, px(total), y + 42, SOFT, 1.5, "3 3")
    y = 34 + 42 * 4 + 6
    s.text(x0 - 10, y + 20, "together", 14, "end", bold=True)
    s.rect(px(0), y, px(total) - px(0), 28, BLUE, BLUE, 2, 0)
    s.text(px(95), y + 19, num(total), 14, "middle", "#ffffff", bold=True)
    s.line(px(170), 30, px(170), y + 36, ORANGE, 2, "6 4")
    s.text(px(170), y + 54, "170: too weak", 13, "middle")
    s.line(px(190), 24, px(190), y + 36, INK, 2, "6 4")
    s.text(px(190), 18, "190: holds", 13, "middle")
    s.text(8, 298, "The wind can blow from both sides. Here it adds to the", 13, fill=SOFT)
    s.text(8, 316, "other loads; in another place, another mix is the worst.", 13, fill=SOFT)
    return s


WATER = "#cfe2f5"
#: The dam, the turbine and the containment wall of the guide: the last value that still passes.
UPLIFT_LAST, LENGTH_LAST, LOSS_LAST = 0.831, 160.62, 0.2335


def gauge(s: Svg, y: float, lo: float, hi: float, proved: tuple, last: float, title: str,
          show) -> None:
    """A bar with three parts: proved, room that is left, and where the claim is false."""
    x0, x1 = 12, 428
    px = lambda v: x0 + (x1 - x0) * (v - lo) / (hi - lo)      # noqa: E731
    s.text(x0, y - 12, title, 14, bold=True)
    s.rect(x0, y, x1 - x0, 30, "#ffffff", INK, 1.5, 0)
    s.rect(px(proved[0]), y, px(proved[1]) - px(proved[0]), 30, PALE, BLUE, 2.5, 0)
    s.rect(px(last), y, x1 - px(last), 30, "url(#h)", ORANGE, 2, 0)
    s.text((px(proved[0]) + px(proved[1])) / 2, y + 20, "proved", 14, "middle", bold=True)
    s.line(px(last), y - 4, px(last), y + 38, INK, 2.5)
    for v in proved:
        s.text(px(v), y + 48, show(v), 13, "middle", SOFT)
    s.text(px(last), y + 54, show(last), 15, "middle", bold=True)
    s.text(px(last), y + 71, "the limit", 13, "middle")


def turbine(s: Svg, x: float, top: float, foot: float, blade: float, width: float = 4) -> None:
    """A wind turbine: a tower from ``foot`` to ``top`` and three blades."""
    s.line(x, foot, x, top, INK, width)
    for a in (-90, 30, 150):
        s.line(x, top, x + blade * math.cos(math.radians(a)),
               top + blade * math.sin(math.radians(a)), INK, 2.5)
    s.dot(x, top, 4, INK)


def energy() -> Svg:
    """The four works of part B in one landscape, with the section of each."""
    s = Svg(262, "Four energy works, and the section that checks each")
    s.rect(4, 168, 132, 34, WATER, r=0)                                     # sea
    s.path([(0, 202), (136, 202), (150, 160), (440, 160)], INK, 2)
    turbine(s, 46, 62, 226, 38)
    turbine(s, 104, 92, 222, 28, 3)
    s.path([(182, 160), (182, 84), (234, 84), (234, 160)], INK, 2.5, "#ffffff")     # containment
    s.path([(182 + 26 - 26 * math.cos(math.pi * i / 20), 84 - 26 * math.sin(math.pi * i / 20))
            for i in range(21)], INK, 2.5, "#ffffff")
    s.rect(246, 112, 72, 48, "#ffffff", INK, 2.5, 0)                        # turbine hall
    s.rect(262, 138, 40, 8, PALE, INK, 1.5, 0)
    s.line(268, 146, 268, 160, INK, 3)
    s.line(296, 146, 296, 160, INK, 3)
    s.rect(266, 126, 32, 12, BLUE, INK, 1, 3)
    s.path([(374, 160), (380, 78), (440, 78), (440, 160)], "none", 0, WATER, close=True)
    s.path([(338, 160), (374, 70), (382, 70), (382, 160)], INK, 2.5, PALE, close=True)     # dam
    s.line(382, 78, 440, 78, BLUE, 2)
    marks = ((74, 18, "7", "offshore wind"), (196, 42, "8", "containment"),
             (258, 94, "9", "turbine"), (366, 50, "6", "dam"))
    for x, y, n, t in marks:
        s.dot(x, y, 11, BLUE)
        s.text(x, y + 5, n, 14, "middle", "#ffffff", bold=True)
        s.text(x + 16, y + 5, t, 14, bold=True)
    s.text(8, 252, "The numbers are the sections of the guide. All data are invented.", 13,
           fill=SOFT)
    return s


def minute() -> Svg:
    """What Englib does, in three steps and two answers."""
    s = Svg(300, "Englib in one minute")
    s.box(8, 8, 424, 52, ["You calculate, as today",
                           "Excel, Python, MATLAB, a finite element program"],
          "#ffffff", INK, size=16)
    s.line(220, 60, 220, 82, arrow=True)
    s.box(8, 84, 424, 52, ["You say what must hold, and for which range",
                           "“safety at least 1.2, for every water level from 40 to 48 m”"],
          "#ffffff", INK, size=16)
    s.line(220, 136, 220, 158, arrow=True)
    s.box(8, 160, 424, 34, ["Englib checks every case in the range"], BLUE, BLUE, size=16)
    s.parts[-1] = s.parts[-1].replace(f'fill="{INK}"', 'fill="#ffffff"')
    s.line(112, 194, 112, 216, arrow=True)
    s.line(328, 194, 328, 216, arrow=True)
    s.box(8, 218, 208, 76, ["Proved", "for all of them,", "not only those you tried"], size=17)
    s.box(224, 218, 208, 76, ["Refused", "a case that fails, and", "often a fix"],
          WARM, ORANGE, size=17)
    return s


def dam() -> Svg:
    s = Svg(392, "Forces on a gravity dam, and how far the uplift may rise")
    base, top = 232, 52                                # 50 m of concrete
    level = base - (base - top) * 48 / 50
    heel, toe = 170, 322                               # 42 m at the base
    s.path([(10, base), (heel, base), (heel, level), (10, level)], "none", 0, WATER, close=True)
    s.line(10, level, heel, level, BLUE, 2)
    s.text(16, level - 8, "water, 40 to 48 m", 13)
    s.path([(heel, base), (heel, top), (heel + 10, top), (toe, base)], INK, 2.5, "#ffffff",
           close=True)
    ground(s, 4, 436, base)
    for i in range(2, 6):
        y = level + (base - level) * i / 5.3
        s.line(heel - 78 * i / 5.3, y, heel - 2, y, BLUE, 2, arrow=True)
    s.text(18, 156, "push", 14, bold=True)
    s.line(212, 128, 212, 196, INK, 3, arrow=True)
    s.text(221, 176, "weight", 14, bold=True)
    for i in range(6):
        x, h = heel + 6 + 26 * i, 38 * (1 - i / 6)
        s.line(x, base + 10 + h, x, base + 8, ORANGE, 2)
        s.path([(x - 4, base + 13), (x, base + 6), (x + 4, base + 13)], ORANGE, 2)
    s.text(heel + 84, base + 42, "uplift: water under the dam", 13, bold=True)
    s.text(334, 196, "friction holds", 13)
    s.line(430, 216, 334, 216, INK, 2.5, arrow=True)
    gauge(s, 314, 0, 1, (0.2, 0.6), UPLIFT_LAST, "Uplift: 0 is a dry base, 1 is no working drain",
          lambda v: num(v).rstrip("0"))
    return s


def offshore() -> Svg:
    s = Svg(372, "Keep the natural frequency between the two beats of the rotor")
    s.rect(4, 132, 186, 54, WATER, r=0)
    s.line(4, 132, 190, 132, BLUE, 2)
    turbine(s, 92, 54, 230, 46, 6)
    s.path([(4, 186), (62, 186), (82, 202), (102, 202), (122, 186), (190, 186)], INK, 2)
    s.line(112, 54, 168, 54, SOFT, 1, "3 3")
    s.line(104, 218, 168, 218, SOFT, 1, "3 3")
    s.line(160, 136, 160, 56, INK, 1.5, arrow=True)
    s.line(160, 136, 160, 216, INK, 1.5, arrow=True)
    s.text(170, 104, "free length", 13, bold=True)
    s.text(170, 121, "130 to 145 m", 13)
    s.text(8, 222, "scour", 14, bold=True)
    s.line(50, 214, 80, 202, INK, 1.5, arrow=True)
    s.text(206, 180, "It grows when the sea digs a", 13)
    s.text(206, 197, "hole round the foot (scour).", 13)
    x0, x1, y = 14, 426, 316
    px = lambda f: x0 + (x1 - x0) * f / 0.5      # noqa: E731
    s.text(8, 254, "Swings per second (Hz)", 14, bold=True)
    for lo, hi, t in ((0.10, 0.16, "1 × rotor"), (0.30, 0.48, "3 × rotor: blades")):
        s.rect(px(lo), y - 36, px(hi) - px(lo), 36, "url(#h)", ORANGE, 2, 0)
        s.text((px(lo) + px(hi)) / 2, y - 42, t, 13, "middle")
    s.rect(px(0.2098), y - 36, px(0.2643) - px(0.2098), 36, PALE, BLUE, 2.5, 0)
    s.text(px(0.237), y - 13, "ours", 14, "middle", bold=True)
    s.line(x0, y, x1, y, INK, 2)
    for f in (0, 0.1, 0.2, 0.3, 0.4, 0.5):
        s.line(px(f), y, px(f), y + 6, INK, 1.5)
        s.text(px(f), y + 22, f"{f:g}", 13, "middle", SOFT)
    s.text(8, 364, "With more scour, our bar moves to the left, to the first beat.", 13, fill=SOFT)
    return s


def containment() -> Svg:
    s = Svg(346, "Tendons press the concrete together; the pressure pulls it apart")
    x0, x1, top, foot, t = 34, 194, 92, 226, 16
    mid, r = (x0 + x1) / 2, (x1 - x0) / 2
    arc = lambda q: [(mid - q * math.cos(math.pi * i / 24),      # noqa: E731
                      top - 0.72 * q * math.sin(math.pi * i / 24)) for i in range(25)]
    s.path([(x0, foot)] + arc(r) + [(x1, foot), (x1 - t, foot)] + arc(r - t)[::-1]
           + [(x0 + t, foot)], INK, 2, PALE, close=True)
    ground(s, 4, 232, foot)
    for y in (112, 136, 160, 184, 208):
        s.dot(x0 + t / 2, y, 3.5, ORANGE, INK)
        s.dot(x1 - t / 2, y, 3.5, ORANGE, INK)
    for y in (124, 160, 196):
        s.line(mid + 12, y, x1 - t - 3, y, INK, 2, arrow=True)
        s.line(mid - 12, y, x0 + t + 3, y, INK, 2, arrow=True)
    s.text(mid, 104, "pressure", 14, "middle", bold=True)
    s.line(252, 108, x1 - 2, 112, SOFT, 1.5, arrow=True)
    s.text(258, 104, "steel tendons pull", 13, bold=True)
    s.text(258, 121, "round the wall and press", 13)
    s.text(258, 138, "the concrete", 13)
    s.text(258, 174, "Each year they lose", 13)
    s.text(258, 191, "a little of their force.", 13)
    gauge(s, 272, 0, 0.3, (0.05, 0.20), LOSS_LAST, "Force lost by the tendons",
          lambda v: f"{100 * v:.0f} %")
    return s


def turbine_table() -> Svg:
    s = Svg(338, "A turbine on its concrete table, and its frequencies")
    ground(s, 30, 410, 176)
    s.rect(70, 84, 300, 22, PALE, INK, 2.5, 0)
    for x in (82, 208, 334):
        s.rect(x, 106, 24, 70, PALE, INK, 2, 0)
    s.path([(96, 78), (96, 48), (168, 34), (168, 78)], INK, 2, "#ffffff", close=True)
    s.path([(178, 78), (178, 34), (250, 48), (250, 78)], INK, 2, "#ffffff", close=True)
    s.rect(270, 42, 76, 36, "#ffffff", INK, 2, 3)
    s.line(84, 62, 356, 62, INK, 4)
    s.text(132, 24, "turbine", 13, "middle")
    s.text(308, 32, "generator", 13, "middle")
    x0, x1, y = 20, 424, 278
    px = lambda f: x0 + (x1 - x0) * f / 60      # noqa: E731
    s.text(8, 206, "Natural frequencies of the table (Hz)", 14, bold=True)
    s.rect(px(22.5), y - 40, px(27.5) - px(22.5), 40, "url(#h)", ORANGE, 2, 0)
    s.text(px(25), y - 46, "1500 rpm", 13, "middle")
    s.rect(px(45), y - 40, px(55) - px(45), 40, PALE, BLUE, 2, 0)
    s.text(px(50), y - 46, "3000 rpm", 13, "middle")
    s.line(x0, y, x1, y, INK, 2)
    for f, v in ((7.12, "7.1"), (17.0, "17.0"), (25.79, "25.8")):
        s.line(px(f), y - 30, px(f), y, INK, 4.5)
        if f < 20:
            s.text(px(f), y - 36, v, 14, "middle", bold=True)
        else:
            s.text(px(27.5) + 6, y - 12, v, 14, bold=True)
    for f in range(0, 61, 10):
        s.line(px(f), y, px(f), y + 6, INK, 1.5)
        s.text(px(f), y + 22, str(f), 13, "middle", SOFT)
    s.text(8, 328, "3000 rpm: no frequency is near. 1500 rpm: one is in the band.", 13, fill=SOFT)
    return s


def lift() -> Svg:
    s = Svg(330, "Two places for the crane: one lift is allowed, the other is not")
    x0, x1, y0, y1 = 52, 424, 30, 262
    px = lambda r: x0 + (x1 - x0) * (r - 15) / 37      # noqa: E731
    py = lambda w: y1 - (y1 - y0) * w / 450            # noqa: E731
    chart = ((20, 420), (30, 300), (40, 210), (50, 150))
    s.text(8, 18, "Load (t)", 14, bold=True)
    for w in (0, 100, 200, 300, 400):
        s.line(x0, py(w), x1, py(w), GRID, 1)
        s.text(x0 - 8, py(w) + 5, str(w), 13, "end", SOFT)
    steps, last = [], 15
    for r, w in chart:
        steps += [(px(last), py(w)), (px(r), py(w))]
        last = r
    s.path([(px(15), y1)] + steps + [(px(50), y1)], "none", 0, PALE, close=True)
    s.path(steps + [(px(50), y1)], BLUE, 2.5)
    s.text(px(17), py(60), "allowed by the crane's chart", 14, bold=True)
    for r, t, ok in ((28, "28 m: proved", True), (34, "34 m: refused", False)):
        s.dot(px(r), py(280), 8, BLUE if ok else ORANGE, INK)
        if ok:
            s.text(px(r) - 12, py(280) + 24, t, 14, "end", bold=True)
        else:
            s.text(px(r) + 14, py(280) + 5, t, 14, bold=True)
    s.line(px(33.2), py(300), px(30.4), py(300), INK, 2, arrow=True)
    s.text(px(31), py(322), "fix: within 30 m", 13)
    for r in (20, 30, 40, 50):
        s.text(px(r), y1 + 18, str(r), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "distance from the crane to the hook (m)", 13, "middle", SOFT)
    s.text(8, 324, "A nacelle of 280 t. The chart is read at the next larger distance.", 13,
           fill=SOFT)
    return s


def project() -> Svg:
    """When Englib helps, from the first sketch to the years of service."""
    s = Svg(366, "When Englib helps, from the first sketch to the years of service")
    rows = (("First design", "sizes are not fixed yet", "prove the formula for the whole range"),
            ("Calculation note", "results of a big program",
             "check its result, and keep the proof"),
            ("A change", "a load, a span, a crane", "run it again: it stops if a claim fails"),
            ("On the site", "lifts, as-built sizes", "is the real value inside the range?"),
            ("In service", "drains, scour, tendons", "compare each measurement with the proof"))
    s.line(20, 20, 20, 340, BLUE, 3)
    for i, (when, what, how) in enumerate(rows):
        y = 4 + 72 * i
        s.dot(20, y + 31, 9, BLUE)
        s.rect(42, y, 392, 62, PALE if i % 2 == 0 else "#ffffff", BLUE, 1.5, 6)
        s.text(54, y + 25, when, 16, bold=True)
        s.text(424, y + 25, what, 13, "end", SOFT)
        s.text(54, y + 48, how, 14)
    return s


FIGURES = {"energy": energy, "minute": minute, "dam": dam, "offshore": offshore,
           "containment": containment, "turbine-table": turbine_table, "lift": lift,
           "project": project, "hall": hall, "too-much-sag": too_much_sag,
           "combinations": combinations, "points-or-all": points_or_all,
           "claims": claims, "pipeline": pipeline, "buckling": buckling,
           "truss": truss, "mechanism": mechanism,
           "collapse": collapse, "concrete": concrete, "footing": footing, "wall": wall,
           "sway": sway, "water": water, "load-tests": load_tests,
           "meshes": meshes, "chooser": chooser}


if __name__ == "__main__":
    sys.exit(write(FIGURES, HERE))

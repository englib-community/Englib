#!/usr/bin/env python3
"""Draw the figures of the general documents (README, daily usage, ...) as SVG files beside this
script.

    python3 docs/figures/figures.py            # write them
    python3 docs/figures/figures.py --check    # exit status 1 if one is out of date

The numbers are those of the examples in the documents, calculated here. Standard library only.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from guide_svg import BLUE, GRID, INK, ORANGE, PALE, SOFT, WARM, Svg, num, write  # noqa: E402

#: The steel beam: section modulus of the IPE 300 (m³), greatest stress (Pa).
MODULUS, LIMIT = 557e-6, 235e6


def axes(s: Svg, box, xs, ys, xticks, yticks, xlabel, ylabel, digits=(0, 0)):
    """A grid in ``box`` (left, top, right, bottom); returns the two scales."""
    left, top, right, bottom = box
    s.text(8, top - 18, ylabel, 14, bold=True)

    def fx(v):
        return left + (right - left) * (v - xs[0]) / (xs[1] - xs[0])

    def fy(v):
        return bottom - (bottom - top) * (v - ys[0]) / (ys[1] - ys[0])

    for v in yticks:
        s.line(left, fy(v), right, fy(v), GRID, 1)
        s.text(left - 8, fy(v) + 5, num(v, digits[1]), 13, "end", SOFT)
    for v in xticks:
        s.text(fx(v), bottom + 18, num(v, digits[0]), 13, "middle", SOFT)
    s.text((left + right) / 2, bottom + 37, xlabel, 13, "middle", SOFT)
    return fx, fy


def label(s: Svg, x, y, w, lines, stroke=ORANGE):
    """A small white box with text, the first line in bold."""
    s.rect(x, y, w, 8 + 17 * len(lines), "#ffffff", stroke, 1, 3)
    for i, t in enumerate(lines):
        s.text(x + 7, y + 17 + 17 * i, t, 13, bold=i == 0)


def fan_speed() -> Svg:
    s = Svg(344, "Both ends of the speed range pass, and the fan shakes too much in between")
    fx, fy = axes(s, (54, 34, 424, 268), (500, 1900), (0, 1.1), range(600, 1801, 300),
                  (0, 0.25, 0.5, 0.75, 1.0), "speed (rpm)", "Movement (mm)", (0, 2))

    def move(rpm):
        r = rpm / 1200
        return 0.1 * r**2 / math.sqrt((1 - r**2)**2 + (0.1 * r)**2)

    speeds = range(600, 1801, 5)
    high = [v for v in speeds if move(v) > 0.25]
    s.path([(fx(high[0]), fy(0.25))] + [(fx(v), fy(move(v))) for v in high]
           + [(fx(high[-1]), fy(0.25))], "none", 0, "url(#h)", close=True)
    s.rect(fx(600), fy(0.25), fx(1000) - fx(600), fy(0) - fy(0.25), PALE, BLUE, 2.5, 0)
    s.text(fx(760), fy(0.17), "proved", 14, "middle", bold=True)
    s.line(fx(500), fy(0.25), fx(1900), fy(0.25), INK, 1.5, "6 4")
    s.text(fx(520), fy(0.28), "limit 0.25 mm", 13)
    s.path([(fx(v), fy(move(v))) for v in speeds], ORANGE, 2.5)
    for v in (600, 1800):
        s.dot(fx(v), fy(move(v)), 6, INK)
    s.text(fx(620), fy(0.08), "fine", 13)
    s.text(fx(1800), fy(0.31), "fine", 13, "middle")
    label(s, fx(1290), fy(1.0), 150, ["1.00 mm here", "near 1200 rpm"])
    s.text(8, 326, "Hatched: too much. The two ends alone would not show it.", 13, fill=SOFT)
    return s


def every_case() -> Svg:
    s = Svg(344, "Every load and span in the ranges is proved; a longer span breaks the claim")
    fx, fy = axes(s, (54, 34, 424, 268), (5.6, 6.8), (18, 28), (5.6, 5.8, 6.0, 6.2, 6.4, 6.6, 6.8),
                  range(18, 29, 2), "span (m)", "Load (kN/m)", (1, 0))

    def span(w):
        return math.sqrt(8 * MODULUS * LIMIT / (w * 1e3))

    lo = 8 * MODULUS * LIMIT / 6.8**2 / 1e3
    ws = [28 - (28 - lo) * i / 40 for i in range(41)]
    edge = [(fx(span(w)), fy(w)) for w in ws]
    s.path(edge + [(fx(6.8), fy(28))], "none", 0, "url(#h)", close=True)
    s.path(edge, ORANGE, 2.5)
    s.rect(fx(5.8), fy(25), fx(6.2) - fx(5.8), fy(20) - fy(25), PALE, BLUE, 2.5, 0)
    s.text(fx(6.0), fy(22.7), "all proved", 15, "middle", bold=True)
    s.text(fx(6.0), fy(21.8), "in one step", 13, "middle", SOFT)
    s.path([(fx(6.2), fy(25)), (fx(6.6), fy(25)), (fx(6.6), fy(20)), (fx(6.2), fy(20))],
           INK, 1.5, dash="5 4")
    s.dot(fx(6.6), fy(25), 6, INK)
    label(s, fx(6.29), fy(27.7), 126, ["244 MPa here", "25 kN/m, 6.6 m"])
    s.text(fx(6.4), fy(20.4), "longer spans", 13, "middle")
    s.text(8, 326, "Hatched: the stress is above 235 MPa.", 13, fill=SOFT)
    return s


def how_it_works() -> Svg:
    s = Svg(420, "Your program calculates, Englib checks, and the model stays your task")
    s.box(20, 8, 400, 60, ["Your calculation", "Python, MATLAB, C++, a finite element program, …"],
          "#ffffff", ORANGE, "6 4")
    s.text(232, 92, "nobody has to trust it", 13, fill=SOFT)
    s.line(220, 68, 220, 104, arrow=True)
    s.box(20, 106, 400, 60, ["Certificate", "a small file: the claim, and why it is true"],
          "#ffffff", INK)
    s.line(220, 166, 220, 202, arrow=True)
    s.box(20, 204, 400, 60, ["englib-check", "calculates again, with exact fractions"])
    for x, t, u, kind in ((78, "Proved", "for every value", 0), (220, "False", "and where", 1),
                          (362, "Not decided", "and why", 1)):
        s.line(x, 264, x, 296, arrow=True)
        s.box(x - 62, 298, 124, 54, [t, u], "#ffffff" if kind else PALE,
              ORANGE if kind else BLUE, "6 4" if kind else "")
    s.text(220, 384, "The rules of englib-check are proved in Lean.", 14, "middle", bold=True)
    s.text(220, 404, "That your model fits the real thing stays your task.", 14, "middle")
    return s


def guard() -> Svg:
    s = Svg(368, "Prove once, then guard each call")
    s.text(8, 18, "Once, on your machine", 14, bold=True)
    s.box(8, 30, 196, 58, ["Search and check", "for all the ranges"])
    s.line(204, 59, 234, 59, arrow=True)
    s.box(236, 30, 196, 58, ["Stored proof", "two files in a folder"], "#ffffff", INK)
    s.line(8, 112, 432, 112, GRID, 1.5)
    s.text(8, 138, "At each call, in your program", 14, bold=True)
    s.line(334, 88, 334, 150, SOFT, 1.5, "4 3", True)
    s.box(8, 152, 128, 58, ["A call", "with its inputs"], "#ffffff", INK)
    s.line(136, 181, 170, 181, arrow=True)
    s.box(172, 152, 260, 58, ["Guard", "are the inputs in the proved ranges?"])
    s.line(236, 210, 236, 258, arrow=True)
    s.text(226, 240, "yes", 14, "end", bold=True)
    s.line(372, 210, 372, 258, arrow=True)
    s.text(382, 240, "no", 14, bold=True)
    s.box(148, 260, 150, 58, ["It runs", "the claim holds"])
    s.box(312, 260, 120, 58, ["It stops", "OutsideProof"], "#ffffff", ORANGE, "6 4")
    s.text(8, 350, "The guard only compares numbers: nothing is searched again.", 13, fill=SOFT)
    return s


def pump_head() -> Svg:
    s = Svg(348, "The head lost in the pipe, and the head that the pump gives")
    fx, fy = axes(s, (44, 34, 424, 268), (0.8, 2.2), (0, 12),
                  (0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2), range(0, 13, 2),
                  "speed of the water (m/s)", "Head (m)", (1, 0))

    def head(lam, v):
        return lam * 500 / 0.2 * v**2 / (2 * 9.81)

    vs = [1 + 0.6 * i / 20 for i in range(21)]
    s.path([(fx(v), fy(head(0.019, v))) for v in vs]
           + [(fx(v), fy(head(0.016, v))) for v in reversed(vs)], BLUE, 2.5, PALE, close=True)
    ext = [1.6 + 0.5 * i / 20 for i in range(21)]
    s.path([(fx(v), fy(head(0.019, v))) for v in ext], ORANGE, 2.5, dash="6 4")
    s.line(fx(0.8), fy(7), fx(2.2), fy(7), INK, 2)
    s.text(fx(0.84), fy(7) - 8, "the pump gives 7 m", 14, bold=True)
    s.text(fx(0.95), fy(5.2), "all proved", 14, bold=True)
    s.line(fx(1.15), fy(4.95), fx(1.32), fy(3.7), INK, 1.2)
    s.dot(fx(2), fy(head(0.019, 2)), 6, INK)
    label(s, fx(1.47), fy(11.4), 118, ["9.7 m lost", "at 2 m/s"])
    s.line(fx(1.699), fy(0), fx(1.699), fy(7), INK, 1.5, "4 3")
    s.text(fx(1.72), fy(1.0), "fix: 1.699", 13)
    s.text(8, 330, "The band covers every friction factor from 0.016 to 0.019.", 13, fill=SOFT)
    return s


def storeys() -> Svg:
    s = Svg(330, "A frame of three storeys in the wind: how far each floor moves")
    loads, stiffness, moves, total = (50, 100, 150), 40, [], 0.0
    for i in range(3):
        total += sum(loads[i:]) / stiffness
        moves.append(total)
    base, x0, wide, scale = 292, 110, 130, 5.0
    s.line(80, base, 300, base, INK, 2)
    s.line(x0, base, x0, 58, SOFT, 1.5, "4 4")
    pts = [(0.0, base)] + [(m * scale, base - 78 * (i + 1)) for i, m in enumerate(moves)]
    for off in (x0, x0 + wide):
        s.path([(off + dx, y) for dx, y in pts], BLUE, 3)
    for (dx, y), load, m in zip(pts[1:], loads, moves):
        s.line(x0 + dx, y, x0 + wide + dx, y, BLUE, 5)
        s.line(48, y, 100, y, INK, 2.5, arrow=True)
        s.text(8, y - 8, f"{load} kN", 14)
        s.text(x0 + wide / 2 + dx, y + 20, f"{num(m, 1)} mm", 14, "middle", bold=True)
    for limit, dash, t in ((18, "", "18 mm: proved"), (15, "5 4", "limit of 15 mm: refused")):
        x = x0 + wide + limit * scale
        s.line(x, 14, x, base, ORANGE, 2, dash)
        s.text(x - 6 if dash else x + 6, 26, t, 13, "end" if dash else "start")
    s.text(8, 318, "The movements are drawn much larger than they are.", 13, fill=SOFT)
    return s


def tank() -> Svg:
    s = Svg(348, "The level in the tank over ten minutes, for two inflows")
    fx, fy = axes(s, (48, 34, 424, 268), (0, 10), (0, 2), range(0, 11, 2), (0, 0.5, 1, 1.5, 2),
                  "time (minutes)", "Level (m)", (0, 1))

    def path(inflow):
        h, pts = 0.2, [(0.0, 0.2)]
        for i in range(1, 601):         # one second at a time, midpoint rule
            def rate(level):
                return (inflow - 0.01 * math.sqrt(2 * 9.81 * level)) / 2
            h += rate(h + rate(h) / 2)
            if i % 10 == 0:
                pts.append((i / 60, h))
        return [(fx(t), fy(v)) for t, v in pts]

    s.rect(fx(0), fy(2), fx(10) - fx(0), fy(1.5) - fy(2), "url(#h)", "none", 0, 0)
    s.line(fx(0), fy(1.5), fx(10), fy(1.5), ORANGE, 2)
    s.path(path(0.06), INK, 2.5, dash="6 4")
    s.path(path(0.05), BLUE, 3)
    label(s, fx(0.2), fy(1.95), 104, ["overflow"])
    s.text(fx(5.6), fy(1.07), "50 L/s: proved", 14, bold=True)
    s.text(fx(5.6), fy(1.37), "60 L/s: refused", 14, bold=True)
    s.line(fx(5.5), fy(1.42), fx(4.4), fy(1.62), INK, 1.2)
    s.text(8, 330, "The proof is about the true level, not only the simulated one.", 13, fill=SOFT)
    return s


def dispatch() -> Svg:
    s = Svg(276, "Two plans for 500 MW, and their cost")
    cost = (20, 35, 50)
    for y, name, plan, ok in ((44, "Plan of the solver", (200, 250, 50), True),
                              (156, "Plan made by hand", (200, 0, 300), False)):
        total = sum(c * p for c, p in zip(cost, plan))
        s.text(8, y - 12, name, 14, bold=True)
        s.text(432, y - 12, f"{total:,} € per hour".replace(",", " "), 14, "end", bold=True)
        x = 8.0
        for p, c, fill in zip(plan, cost, (PALE, "#ffffff", WARM)):
            if p:
                w = 424 * p / 500
                s.rect(x, y, w, 44, fill, INK, 1.5, 0)
                s.text(x + w / 2, y + 19, f"{p}" + (" MW" if p > 99 else ""), 13, "middle",
                       bold=True)
                s.text(x + w / 2, y + 36, f"{c} €", 13, "middle", SOFT)
                x += w
        s.text(8, y + 64, "proved: no plan is cheaper" if ok else
               "refused: 3 750 € per hour more than the best", 13, fill=SOFT)
    s.text(8, 262, "In each box: the power of a plant, and its price for one MWh.", 13, fill=SOFT)
    return s


def switching() -> Svg:
    s = Svg(330, "The state stays inside ellipses that shrink at every step, "
                 "whatever the switching")
    modes = (((0.6, 0.5), (-0.3, 0.7)), ((0.7, -0.2), (0.6, 0.5)))
    # P and rho as englib.lyapunov(modes) gives them, rounded. The claim is checked again here.
    p, rho = (889.336, -147.638, 794.911), 0.7917
    for (a, b), (c, d) in modes:
        q11 = rho * p[0] - (p[0] * a * a + 2 * p[1] * a * c + p[2] * c * c)
        q12 = rho * p[1] - (p[0] * a * b + p[1] * (a * d + b * c) + p[2] * c * d)
        q22 = rho * p[2] - (p[0] * b * b + 2 * p[1] * b * d + p[2] * d * d)
        assert q11 > 0 and q11 * q22 - q12 * q12 > 0, "P does not show the claim"
    cx, cy, scale = 148, 148, 118
    x = (0.45, 0.85)
    v0 = p[0] * x[0]**2 + 2 * p[1] * x[0] * x[1] + p[2] * x[1]**2
    l11 = math.sqrt(p[0])               # P = L Lᵀ, so V(x) = |Lᵀ x|²
    l21 = p[1] / l11
    l22 = math.sqrt(p[2] - l21**2)
    for k in range(0, 9, 2):
        r, ring = math.sqrt(v0 * rho**k), []
        for t in range(60):
            v = r * math.sin(t / 60 * math.tau) / l22
            u = (r * math.cos(t / 60 * math.tau) - l21 * v) / l11
            ring.append((cx + scale * u, cy - scale * v))
        s.path(ring, BLUE, 1.5, PALE if k == 0 else "none", "" if k == 0 else "4 3", close=True)
    pts = [x]
    for m in (0, 1, 1, 0, 0, 1, 0, 1, 1, 0):
        (a, b), (c, d) = modes[m]
        x = (a * x[0] + b * x[1], c * x[0] + d * x[1])
        pts.append(x)
    draw = [(cx + scale * a, cy - scale * b) for a, b in pts]
    s.path(draw, ORANGE, 2)
    for q in draw:
        s.dot(*q, 4, INK)
    s.text(draw[0][0] + 9, draw[0][1] - 8, "start", 14, bold=True)
    s.text(300, 90, "Each dot is one", 13)
    s.text(300, 108, "step, with one of", 13)
    s.text(300, 126, "the controllers.", 13)
    s.text(300, 160, "Each ellipse is", 13)
    s.text(300, 178, "a proved limit", 13)
    s.text(300, 196, "after some steps.", 13)
    s.text(8, 318, "The limits hold for every order of switching.", 13, fill=SOFT)
    return s


def simulation() -> Svg:
    s = Svg(420, "From reality to the number of a simulation, and the question at each step")
    rows = (("Reality", "the pump, the heart, the wing"),
            ("Equations", "the model that you chose"),
            ("Program", "the code that solves them"),
            ("Number", "the result that you publish"))
    asks = (("Validation", "do they describe reality?"),
            ("Code verification", "does it solve them rightly?"),
            ("Solution verification", "is the mesh fine enough?"))
    for i, (a, b) in enumerate(rows):
        s.box(8, 8 + 96 * i, 196, 56, [a, b], "#ffffff" if i == 0 else PALE,
              ORANGE if i == 0 else BLUE, "6 4" if i == 0 else "", 15)
        if i < 3:
            s.line(106, 64 + 96 * i, 106, 102 + 96 * i, arrow=True)
            s.text(222, 78 + 96 * i, asks[i][0], 15, bold=True)
            s.text(222, 97 + 96 * i, asks[i][1], 14, fill=SOFT)
    s.text(222, 326, "Uncertainty", 15, bold=True)
    s.text(222, 345, "how sure is it, all together?", 14, fill=SOFT)
    s.text(8, 386, "Each question has checks of its own. What they prove,", 13, fill=SOFT)
    s.text(8, 404, "and what they only estimate, is said on each page.", 13, fill=SOFT)
    return s


def rod() -> Svg:
    s = Svg(250, "A rod that holds a weight: the force, the area of the cut and the rule")
    s.line(30, 20, 150, 20, INK, 2.5)
    for x in range(36, 151, 12):
        s.line(x, 20, x + 7, 12, SOFT, 1)
    s.rect(80, 20, 20, 130, PALE, BLUE, 2, 0)
    s.line(62, 86, 118, 86, ORANGE, 2, "5 3")
    s.text(124, 91, "the cut", 14)
    s.rect(54, 150, 72, 44, "#ffffff", INK, 2)
    s.text(90, 177, "weight", 14, "middle", bold=True)
    s.line(90, 194, 90, 230, INK, 2.5, arrow=True)
    s.text(212, 40, "stress = weight / area", 15, bold=True)
    for y, a, b, ok in ((58, "area 20", "1000 / 20 = 50, at most 60", True),
                        (128, "area 10", "1000 / 10 = 100, above 60", False)):
        s.rect(212, y, 220, 58, PALE if ok else "#ffffff", BLUE if ok else ORANGE, 1.5, 6,
               "" if ok else "6 4")
        s.text(224, y + 24, a + (": accepted" if ok else ": refused"), 14, bold=True)
        s.text(224, y + 44, b, 14, fill=SOFT)
    s.text(212, 212, "load 1000, allowed stress 60", 14, fill=SOFT)
    return s


def contribution() -> Svg:
    s = Svg(376, "The way of a contribution, from an idea to the library")
    steps = (("1 Idea", "a model, a question, a mistake that you found"),
             ("2 Issue or draft", "say it in words; others can help with the Lean"),
             ("3 Files", "the model, a good and a bad example"),
             ("4 Automatic checks", "every proof, on the project's computers"),
             ("5 Review", "does the statement say what an engineer reads?"))
    for i, (a, b) in enumerate(steps):
        blue = i == 3
        s.box(30, 8 + 74 * i, 380, 52, [a, b], PALE if blue else "#ffffff", BLUE if blue else INK)
        if i < 4:
            s.line(220, 60 + 74 * i, 220, 80 + 74 * i, arrow=True)
    return s


def layers() -> Svg:
    s = Svg(396, "The parts of Englib, and which part uses which")
    s.box(8, 8, 424, 54, ["englib-check", "the checker: a program of a few megabytes"])
    s.line(220, 62, 220, 90, arrow=True)
    s.box(8, 92, 424, 54, ["Cert", "reads each kind of certificate, and decides"])
    s.line(220, 146, 220, 174, arrow=True)
    names = ("Civil", "Mechanical", "Electrical", "Control", "…")
    for i, n in enumerate(names):
        s.box(8 + 86 * i, 176, 80, 44, [n], "#ffffff", INK, size=13)
    s.text(8, 240, "one folder for each field; they never use each other", 13, fill=SOFT)
    s.line(220, 248, 220, 268, arrow=True)
    s.box(8, 270, 424, 54, ["Core", "what the fields share: formulas, graphs, equations, units"])
    s.line(220, 324, 220, 344, arrow=True)
    s.box(8, 346, 424, 44, ["Lean, Mathlib, Physlib"], "#ffffff", SOFT, "6 4")
    return s


def certificate() -> Svg:
    s = Svg(306, "The parts of a certificate: the kind, the rule, and the numbers")
    s.rect(8, 8, 268, 214, "#f6f8fa", INK, 1.5)
    code = ('{', '  "kind": "noise-dose",', '  "country": "US",', '  "law": "29-cfr-1910-95",',
            '  "periods": [', '    {"level": 90,', '     "hours": 4},', '    {"level": 94.5,',
            '     "hours": "5/3"}', '  ]', '}')
    for i, line in enumerate(code):
        s.add(f'<text x="18" y="{30 + 18 * i}" font-size="13" fill="{INK}" xml:space="preserve" '
              'font-family="ui-monospace, DejaVu Sans Mono, monospace">'
              + line.replace("&", "&amp;") + "</text>")
    for y, a, b in ((44, "which check", "one page for each"),
                    (80, "which rule", "cited, with a version"),
                    (134, "the numbers", "read exactly"), (172, "a fraction", "as a text")):
        s.line(292, y - 4, 278, y - 4, ORANGE, 2)
        s.text(298, y, a, 14, bold=True)
        s.text(298, y + 17, b, 13, fill=SOFT)
    s.line(140, 222, 140, 246, arrow=True)
    s.box(8, 248, 424, 50, ["OK: the day complies", "or FAIL, with the reason"])
    return s


def noise_dose() -> Svg:
    s = Svg(262, "Two working days and the noise limit of the law")
    s.text(8, 18, "Noise dose of a day: at most 1", 14, bold=True)
    one = 340
    for y, day, parts, ok in ((40, "4 h at 90 dBA, 2 h at 95 dBA", (4 / 8, 2 / 4), True),
                              (140, "4 h at 90 dBA, 2 h at 96 dBA", (4 / 8, 2 / 3), False)):
        x = 8.0
        for part, fill in zip(parts, (PALE, "#ffffff" if ok else WARM)):
            s.rect(x, y, part * one, 40, fill, INK, 1.5, 0)
            s.text(x + part * one / 2, y + 26, num(part, 2), 14, "middle", bold=True)
            x += part * one
        s.text(8, y + 60, day, 14)
        s.text(8, y + 78, f"dose {num(sum(parts), 2)}: " + ("complies" if ok else "refused"), 14,
               bold=True)
    s.line(8 + one, 28, 8 + one, 232, ORANGE, 2.5, "6 4")
    s.text(8 + one, 250, "limit 1", 14, "middle")
    return s


def valid_range() -> Svg:
    s = Svg(262, "A formula fitted to tests is used only where there were tests")
    s.rect(70, 34, 190, 170, PALE, BLUE, 2, 0)
    s.text(165, 26, "the tested range", 14, "middle", bold=True)
    curve = [(30 + 2 * i, 190 - 130 * math.sqrt(i / 180)) for i in range(181)]
    s.path([q for q in curve if q[0] <= 70], ORANGE, 2.5, dash="6 4")
    s.path([q for q in curve if 70 <= q[0] <= 260], BLUE, 2.5)
    s.path([q for q in curve if q[0] >= 260], ORANGE, 2.5, dash="6 4")
    for x, d in ((80, 6), (105, -7), (130, 5), (160, -5), (190, 6), (220, -6), (250, 4)):
        y = 190 - 130 * math.sqrt((x - 30) / 360)
        s.dot(x, y + d, 4.5, INK)
    s.dot(350, 190 - 130 * math.sqrt(320 / 360), 6, ORANGE)
    label(s, 276, 92, 156, ["your case: refused", "no test is near it"])
    s.line(30, 204, 420, 204, INK, 1.5)
    s.text(420, 222, "size", 13, "end", SOFT)
    s.text(8, 250, "Black dots: tests. Line: the formula fitted to them.", 13, fill=SOFT)
    return s


def gate() -> Svg:
    s = Svg(240, "Whoever makes a result, the same checker decides")
    for y, t in ((8, "A solver"), (72, "A person"), (136, "An AI")):
        s.box(8, y, 110, 48, [t], "#ffffff", ORANGE, "6 4")
        s.line(118, y + 24, 162, 96 + (y - 72) * 0.35, arrow=True)
    s.box(166, 60, 118, 72, ["englib-check", "the same rules", "for all"], size=14)
    s.line(284, 84, 318, 52, arrow=True)
    s.line(284, 108, 318, 140, arrow=True)
    s.box(320, 20, 112, 52, ["Proved", "use it"])
    s.box(320, 120, 112, 52, ["Refused", "with the reason"], "#ffffff", ORANGE, "6 4")
    s.text(220, 220, "A wrong result is refused, whoever made it.", 14, "middle", bold=True)
    return s


FIGURES = {
    "fan-speed": fan_speed, "every-case": every_case, "how-it-works": how_it_works, "guard": guard,
    "pump-head": pump_head, "storeys": storeys, "tank": tank, "dispatch": dispatch,
    "switching": switching, "simulation": simulation, "rod": rod, "contribution": contribution,
    "layers": layers, "certificate": certificate, "noise-dose": noise_dose,
    "valid-range": valid_range, "gate": gate,
}


if __name__ == "__main__":
    sys.exit(write(FIGURES, HERE))

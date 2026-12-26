#!/usr/bin/env python3
"""Draw the figures of docs/machine-learning.md as SVG files beside this script.

    python3 docs/ml-guide/figures.py            # write them
    python3 docs/ml-guide/figures.py --check    # exit status 1 if one is out of date

Every number drawn is computed here with englib_cert on the networks of the guide. The figures
are narrow (440 units) to be read on a phone, and are told apart by labels, dashes and hatching
as well as colour, for a grey-scale reader.
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction as F
from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "python")]

from englib_cert import (conformal_threshold, graph_slopes, prune_layers,  # noqa: E402
                         quantize_layer, quantized_net_gap, relu_bounds, relu_equivalence,
                         relu_eval, relu_float_gap, round_layers)
from pump import MARGIN, NET, items, limit  # noqa: E402

W = 440
INK, SOFT, GRID, BLUE, ORANGE = "#191919", "#555555", "#d9d9d9", "#1f5fa8", "#d9702b"
PALE, WARM = "#e8f0f9", "#fbeade"
TOY = [([[1, 1], [1, -1]], [0, 0]), ([[1, 1]], [0])]
BOX = ([0, 0], [1, F(3, 10)])
SPLITS = [32, 4]


class Svg:
    """A small SVG writer."""

    def __init__(self, height: int, title: str):
        self.h, self.title, self.parts = height + 8, title, []

    def add(self, s: str) -> None:
        self.parts.append(s)

    def text(self, x, y, s, size=14, anchor="start", fill=INK, bold=False, mono=False):
        fam = ' font-family="ui-monospace, DejaVu Sans Mono, monospace"' if mono else ""
        self.add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" '
                 f'fill="{fill}"{fam}{" font-weight=" + chr(34) + "700" + chr(34) if bold else ""}>'
                 f'{escape(s)}</text>')

    def line(self, x1, y1, x2, y2, stroke=INK, width=1.5, dash="", arrow=False):
        self.add(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                 f'stroke="{stroke}" stroke-width="{width}"'
                 + (f' stroke-dasharray="{dash}"' if dash else "")
                 + (' marker-end="url(#a)"' if arrow else "") + "/>")

    def rect(self, x, y, w, h, fill="none", stroke="none", width=1.5, r=4, dash=""):
        self.add(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="{r}" '
                 f'fill="{fill}" stroke="{stroke}" stroke-width="{width}"'
                 + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")

    def path(self, pts, stroke=BLUE, width=2.0, fill="none", dash="", close=False):
        d = "M" + " L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + (" Z" if close else "")
        self.add(f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{width}"'
                 + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")

    def dot(self, x, y, r=4, fill=BLUE, stroke="#ffffff"):
        self.add(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="{stroke}" '
                 'stroke-width="1.5"/>')

    def box(self, x, y, w, h, lines, fill=PALE, stroke=BLUE, dash="", size=14):
        """A box with centred lines, the first in bold."""
        self.rect(x, y, w, h, fill, stroke, dash=dash, r=6)
        top = y + h / 2 - (len(lines) - 1) * 9 + 5
        for i, s in enumerate(lines):
            self.text(x + w / 2, top + 18 * i, s, size if i == 0 else 13, "middle",
                      INK if i == 0 else SOFT, bold=i == 0)

    def out(self) -> str:
        return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {self.h}" width="{W}" '
                f'height="{self.h}" role="img" font-family="system-ui, Segoe UI, Helvetica, '
                f'Arial, DejaVu Sans, sans-serif"><title>{escape(self.title)}</title><defs>'
                '<marker id="a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" '
                f'markerHeight="7" orient="auto"><path d="M0 0 L10 5 L0 10 Z" fill="{INK}"/>'
                '</marker><pattern id="h" width="7" height="7" patternUnits="userSpaceOnUse" '
                f'patternTransform="rotate(45)"><rect width="7" height="7" fill="{WARM}"/>'
                f'<line x1="0" y1="0" x2="0" y2="7" stroke="{ORANGE}" stroke-width="2"/></pattern>'
                f'</defs><rect width="{W}" height="{self.h}" fill="#ffffff"/>'
                + "\n".join(self.parts) + "</svg>\n")


def num(v, digits=2) -> str:
    """A number for a label, with a true minus sign."""
    return f"{float(v):.{digits}f}".replace("-", "−")


def pipeline() -> Svg:
    s = Svg(452, "From a trained network to a proved claim")
    s.box(50, 12, 340, 62, ["Your tools", "training, search, any solver: not trusted"],
          "url(#h)", ORANGE)
    s.rect(62, 22, 316, 42, "#ffffff")
    s.text(220, 40, "Your tools", 14, "middle", bold=True)
    s.text(220, 58, "training, search, any solver: not trusted", 13, "middle", SOFT)
    s.line(220, 74, 220, 104, arrow=True)
    s.box(50, 106, 340, 62, ["Certificate (a JSON file)",
                             "weights, input box, claim, and its proof"], "#ffffff", INK)
    s.line(220, 168, 220, 198, arrow=True)
    s.box(50, 200, 340, 62, ["englib-check", "recomputes everything with exact fractions"])
    s.line(140, 262, 100, 298, arrow=True)
    s.line(300, 262, 340, 298, arrow=True)
    s.box(14, 300, 196, 58, ["Accepted", "the claim holds"])
    s.box(230, 300, 196, 58, ["Refused", "with the reason"], "#ffffff", INK, "5 4")
    s.line(112, 390, 112, 360, arrow=True)
    s.box(14, 392, 412, 52, ["Lean theorem, proved once for all certificates",
                             "“if the check passes, the claim is true”"])
    return s


def layers_of_claims() -> Svg:
    s = Svg(368, "What is proved, what is measured, what stays your judgement")
    rows = [("The network as a function", ["bounds, properties, trends, for every",
                                            "input of a set"],
             "PROVED", PALE, BLUE),
            ("The network as deployed", ["rounding, integers, pruning: a bound on",
                                         "the distance to the exact network"], "PROVED*", PALE,
             BLUE),
            ("The network on data", ["error rate, coverage: a probability,",
                                     "if the sample is a fair one"], "PROVED IF", "#ffffff", BLUE),
            ("The network and the world", ["right inputs, right question, right use:",
                                           "tests, standards, judgement"], "NOT PROVED",
             "url(#h)", ORANGE)]
    for i, (a, b, tag, fill, st) in enumerate(rows):
        y = 8 + i * 84
        s.rect(8, y, 424, 74, fill, st, r=6)
        if fill.startswith("url"):
            s.rect(16, y + 7, 408, 60, "#ffffff")
        s.text(22, y + 25, a, 15, bold=True)
        s.text(418, y + 25, tag, 13, "end", INK, True)
        for j, t in enumerate(b):
            s.text(22, y + 45 + 17 * j, t, 13, fill=SOFT)
    s.text(8, 360, "* in the stated model of the arithmetic", 13, fill=SOFT)
    return s


def pump_map() -> Svg:
    s = Svg(452, "The pump monitor: decision boundary, test readings and the box to prove")
    x0, y0, size = 52, 26, 356
    px, py = (lambda q: x0 + size * q), (lambda v: y0 + size * (1 - v))
    s.rect(x0, y0, size, size, "#ffffff", GRID, r=0)
    s.rect(px(0), py(0.3), size, size * 0.3, PALE, BLUE, 2, 0)
    for q, v, a in items(7, 160):
        if a:
            s.path([(px(q) - 4, py(v) + 4), (px(q), py(v) - 4), (px(q) + 4, py(v) + 4)], ORANGE,
                   1.5, "#ffffff", close=True)
        else:
            s.dot(px(q), py(v), 3.2, BLUE)
    s.path([(px(i / 50), py(limit(i / 50))) for i in range(51)], SOFT, 1.5, dash="5 4")
    # The network's own boundary, by bisection on the vibration.
    pts = []
    for i in range(61):
        lo, hi, q = F(1, 5), F(1), F(i, 60)
        for _ in range(14):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if relu_eval(MARGIN, [q, mid])[0] > 0 else (mid, hi)
        pts.append((px(q), py(lo)))
    s.path(pts, INK, 3)
    s.rect(px(0.3), py(0.225), 0.42 * size, 24, "#ffffff", r=3)
    s.text(px(0.51), py(0.225) + 17, "box to prove", 14, "middle", BLUE, True)
    for t in (0, 0.5, 1):
        s.text(px(t), y0 + size + 18, f"{t:g}", 13, "middle", SOFT)
        s.text(x0 - 8, py(t) + 5, f"{t:g}", 13, "end", SOFT)
    s.text(px(0.5), y0 + size + 36, "flow (share of its range)", 13, "middle", SOFT)
    s.text(8, 16, "vibration (1 = 10 mm/s)", 13, fill=SOFT)
    y = 438
    s.dot(58, y - 5, 4)
    s.text(67, y, "normal", 13)
    s.path([(128, y - 1), (132, y - 9), (136, y - 1)], ORANGE, 1.5, "#ffffff", close=True)
    s.text(142, y, "alarm", 13)
    s.line(192, y - 5, 218, y - 5, INK, 3)
    s.text(224, y, "network", 13)
    s.line(290, y - 5, 316, y - 5, SOFT, 1.5, "5 4")
    s.text(322, y, "true limit", 13)
    return s


def toy_net() -> Svg:
    s = Svg(300, "Interval propagation through a network with two neurons")
    cols = [(46, "inputs"), (168, "z = W x"), (290, "a = max(0, z)"), (398, "output")]
    for x, t in cols:
        s.text(x, 20, t, 13, "middle", SOFT)
    ys = (90, 200)
    for a in ys:
        for b, w in zip(ys, ("1", "1") if a == ys[0] else ("1", "−1")):
            s.line(68, a, 144, b, arrow=True)
            t = 0.3
            s.rect(68 + 76 * t - 9, a + (b - a) * t - 10, 20, 17, "#ffffff", r=2)
            s.text(68 + 76 * t, a + (b - a) * t + 4, w, 13, "middle", SOFT)
        s.line(192, a, 266, a, arrow=True)
        s.line(314, a, 378, 145 + (a - 145) * 0.15, arrow=True)
    for x, names, iv in ((46, ("x₁", "x₂"), "[−1, 1]"), (168, ("z₁", "z₂"), "[−2, 2]"),
                         (290, ("a₁", "a₂"), "[0, 2]")):
        for y, n in zip(ys, names):
            s.add(f'<circle cx="{x}" cy="{y}" r="22" fill="{PALE}" stroke="{BLUE}" '
                  'stroke-width="1.5"/>')
            s.text(x, y + 5, n, 15, "middle", bold=True)
            s.text(x, y + 42, iv, 14, "middle", BLUE, True)
    s.add(f'<circle cx="400" cy="145" r="22" fill="{PALE}" stroke="{BLUE}" stroke-width="1.5"/>')
    s.text(400, 150, "y", 15, "middle", bold=True)
    s.text(398, 187, "[0, 4]", 14, "middle", BLUE, True)
    s.text(220, 276, "The true range of y is [0, 2]: z₁ and z₂ cannot both be 2,", 13, "middle")
    s.text(220, 293, "but intervals forget that.", 13, "middle")
    return s


def triangle() -> Svg:
    s = Svg(318, "The three cases of a ReLU over an interval")
    panels = [("off: u ≤ 0", -2, -0.4, "a = 0"), ("on: l ≥ 0", 0.4, 2, "a = z"),
              ("unstable: l < 0 < u", -1.2, 1.8, "a in the triangle")]
    for i, (t, lo, hi, eq) in enumerate(panels):
        if i < 2:
            x, y, k = 8 + 216 * i, 8, 34
            w, h = 208, 132
        else:
            x, y, k, w, h = 8, 150, 48, 424, 160
        s.rect(x, y, w, h, "#ffffff", GRID, r=6)
        s.text(x + 10, y + 20, t, 14, bold=True)
        cx, cy = x + w * (0.5 if i < 2 else 0.34), y + h - 24
        s.line(cx - 2.2 * k, cy, cx + 2.2 * k, cy, SOFT, 1)
        s.line(cx, cy + 6, cx, cy - (1.9 if i < 2 else 2.1) * k, SOFT, 1)
        relu = [(cx - 2.2 * k, cy), (cx, cy), (cx + 1.9 * k, cy - 1.9 * k)]
        if i == 2:
            s.path([(cx + lo * k, cy), (cx, cy), (cx + hi * k, cy - hi * k)], ORANGE, 2,
                   "url(#h)", close=True)
        s.path(relu, SOFT, 1.5, dash="4 3")
        pts = [(cx + z * k, cy - max(0, z) * k) for z in ([lo, hi] if i < 2 else [lo, 0, hi])]
        s.path(pts, BLUE, 4)
        for z, n in ((lo, "l"), (hi, "u")):
            s.line(cx + z * k, cy - 4, cx + z * k, cy + 4)
            s.text(cx + z * k, cy + 18, n, 13, "middle")
        if i < 2:
            s.text(x + 10, y + 42, eq, 14, "start", BLUE, True)
    s.text(272, 176, eq, 14, "start", BLUE, True)
    for j, t in enumerate(("a ≥ 0", "a ≥ z", "a ≤ u (z − l) / (u − l)")):
        s.text(272, 204 + 22 * j, t, 14)
    s.text(272, 278, "blue: the true ReLU", 13, fill=SOFT)
    s.text(272, 296, "hatched: what is allowed", 13, fill=SOFT)
    return s


def toy_bounds() -> Svg:
    rows = [("one interval pass", F(relu_bounds(TOY, [-1, -1], [1, 1], [1, 1])[1][0]))]
    rows += [(f"{k} × {k} cells", F(relu_bounds(TOY, [-1, -1], [1, 1], [k, k])[1][0]))
             for k in (2, 4, 8)]
    rows += [("triangles, no split", F(3)), ("proof tree, 3 leaves", F(2))]
    s = Svg(50 + 34 * len(rows) + 30, "Proved upper bound of the toy network by method")
    s.text(8, 20, "Proved upper bound of y (the truth is 2)", 14, bold=True)
    x0, k = 158, 60
    for i, (n, v) in enumerate(rows):
        y = 38 + 34 * i
        last = i == len(rows) - 1
        s.text(x0 - 8, y + 16, n, 13, "end")
        s.rect(x0, y, float(v) * k, 22, BLUE if last else "#9dbfe3", r=3)
        s.text(x0 + float(v) * k + 6, y + 16, f"{float(v):g}", 14, bold=last)
    s.line(x0 + 2 * k, 32, x0 + 2 * k, 38 + 34 * len(rows), ORANGE, 2, "5 4")
    s.text(x0 + 2 * k, 56 + 34 * len(rows), "truth: 2", 13, "middle")
    return s


def tree() -> Svg:
    s = Svg(372, "The proof tree of the toy network, with the arithmetic of each leaf")
    s.box(120, 8, 200, 48, ["sign of z₁?", "z₁ = x₁ + x₂"], "#ffffff", INK)
    s.line(170, 56, 92, 106, arrow=True)
    s.line(270, 56, 306, 106, arrow=True)
    s.text(70, 84, "z₁ ≤ 0", 14)
    s.text(300, 84, "z₁ ≥ 0", 14)
    s.box(8, 108, 164, 92, ["Leaf 1", "a₁ = 0, so y = a₂", "and a₂ ≤ 2", "y ≤ 2  ✓"])
    s.box(216, 108, 200, 48, ["sign of z₂?", "z₂ = x₁ − x₂"], "#ffffff", INK)
    s.line(270, 156, 160, 236, arrow=True)
    s.line(340, 156, 340, 236, arrow=True)
    s.text(132, 222, "z₂ ≤ 0", 14)
    s.text(350, 206, "z₂ ≥ 0", 14)
    s.box(36, 238, 164, 92, ["Leaf 2", "a₂ = 0, so y = a₁", "and a₁ ≤ 2", "y ≤ 2  ✓"])
    s.box(232, 238, 200, 92, ["Leaf 3", "both on: y = z₁ + z₂", "= 2 x₁, and x₁ ≤ 1",
                              "y ≤ 2  ✓"])
    s.text(220, 360, "Every input falls in at least one leaf, so y ≤ 2 everywhere.", 13, "middle")
    return s


def splits() -> Svg:
    ks = [1, 2, 4, 8, 16, 32, 64]
    vals = [float(relu_bounds(MARGIN, *BOX, [k, 4])[1][0]) for k in ks]
    s = Svg(336, "Interval bound of the pump margin against the number of cells")
    s.text(8, 20, "Proved bound of the margin “alarm − normal”", 14, bold=True)
    x0, x1, y0, y1, lo, hi = 46, 420, 44, 276, -2, 10
    px = lambda i: x0 + 16 + (x1 - x0 - 32) * i / (len(ks) - 1)    # noqa: E731
    py = lambda v: y1 - (y1 - y0) * (v - lo) / (hi - lo)           # noqa: E731
    for v in range(-2, 11, 2):
        s.line(x0, py(v), x1, py(v), INK if v == 0 else GRID, 1.5 if v == 0 else 1)
        s.text(x0 - 6, py(v) + 5, str(v).replace("-", "−"), 13, "end", SOFT)
    s.line(x0, py(-0.8), x1, py(-0.8), ORANGE, 2.5, "7 4")
    s.text(x0 + 6, py(-0.8) + 18, "proof tree with 4 leaves: −0.8", 13)
    s.path([(px(i), py(v)) for i, v in enumerate(vals)], BLUE, 2.5)
    for i, (k, v) in enumerate(zip(ks, vals)):
        s.dot(px(i), py(v), 5)
        s.text(px(i), y1 + 18, str(4 * k), 13, "middle", SOFT)
        if i < 5:
            s.text(px(i) + 9, py(v) - 8, num(v, 1), 13)
    s.text(x1 - 4, py(0) - 50, "below 0: never an alarm", 13, "end", SOFT)
    s.text((x0 + x1) / 2, y1 + 38, "cells of the input box (interval method)", 13, "middle", SOFT)
    s.text(8, 336, "From 128 cells on, the interval bound is below 0 too.", 13, fill=SOFT)
    assert vals[4] > 0 > vals[5]
    return s


def quantised_pump():
    """The int8 network of the guide and the scale of each layer's output."""
    layers, scales, scale, zero = [], [], F(1, 255), -128
    for i, (w, b) in enumerate(NET):
        lo, hi = relu_bounds(NET[:i + 1], [0, 0], [1, 1], [16, 16])
        last = i == len(NET) - 1
        top = max(map(abs, lo + hi)) / 127 if last else max(hi) / 255
        out, out_zero = F(round(top * 2 ** 20), 2 ** 20), 0 if last else -128
        layers.append(quantize_layer(w, b, scale, zero, out, out_zero, relu=not last))
        scales.append(out)
        scale, zero = out, out_zero
    return layers, scales


def budget() -> Svg:
    q, sc = quantised_pump()
    gap = lambda *a, **k: float(sum(relu_float_gap(NET, *BOX, SPLITS, *a, **k)))  # noqa: E731
    dist = lambda n: float(sum(relu_equivalence(NET, n, *BOX, SPLITS)))           # noqa: E731
    rows = [("binary32", gap("binary32")), ("pruned below 0.1", dist(prune_layers(NET, "0.1"))),
            ("binary16", gap("binary16")),
            ("bfloat16, sums in 32", gap("binary32", products="exact", output="bfloat16")),
            ("int8", float(sum(quantized_net_gap(q, sc, NET, F(1, 255), -128, 127, *BOX,
                                                 "tiesAway", splits=SPLITS)))),
            ("bfloat16 only", gap("bfloat16")),
            ("weights to 1 decimal", dist(round_layers(NET, digits=1)))]
    s = Svg(76 + 34 * len(rows) + 26, "Margin budget of each deployment")
    s.text(8, 20, "How much of the proved margin each version may use", 14, bold=True)
    x0, k = 160, 128
    s.line(x0 + 0.8 * k, 34, x0 + 0.8 * k, 50 + 34 * len(rows), ORANGE, 2.5, "7 4")
    for i, (n, v) in enumerate(rows):
        y = 44 + 34 * i
        ok = v < 0.8
        s.text(x0 - 8, y + 16, n, 13, "end")
        s.rect(x0, y, max(2, v * k), 22, BLUE if ok else "url(#h)", "none" if ok else ORANGE, r=3)
        s.text(max(x0 + v * k, x0 + (0.8 * k if 0.4 < v < 0.8 else 0)) + 7, y + 16,
               ("0.00002" if v < 0.001 else f"{v:.2f}") + ("  ✓" if ok else "  ✗"), 13)
    y = 64 + 34 * len(rows)
    s.text(x0 + 0.8 * k, y, "proved margin: 0.8", 13, "middle")
    s.text(8, y + 26, "✓ the claim holds for that version; ✗ not proved for it", 13, fill=SOFT)
    return s


def slopes() -> Svg:
    nodes = []
    for i, (w, b) in enumerate(MARGIN):
        nodes += [{"op": "relu"}] * (i > 0) + [{"op": "dense", "weights": w, "bias": b}]
    whole = graph_slopes(nodes, [0, 0], [1, 1])[0][0][1]
    s = Svg(372, "Least slope of the margin with the vibration, on 12 boxes")
    s.text(8, 20, "Least slope of the margin with the vibration", 14, bold=True)
    x0, y0, cw, ch = 40, 32, 124, 60
    for i in range(3):
        for j in range(4):
            v = graph_slopes(nodes, [F(i, 3), F(j, 4)], [F(i + 1, 3), F(j + 1, 4)])[0][0][1]
            assert v > 0
            x, y = x0 + i * cw, y0 + (3 - j) * ch
            s.rect(x + 1, y + 1, cw - 2, ch - 2, PALE, BLUE, 1, 3)
            s.text(x + cw / 2, y + ch / 2 + 6, "+" + num(v, 1), 16, "middle", bold=True)
    for t in range(0, 5, 2):
        s.text(x0 - 6, y0 + 4 * ch - t * ch + 5, f"{t / 4:g}", 13, "end", SOFT)
    for t in range(4):
        s.text(x0 + t * cw, y0 + 4 * ch + 17, ("0", "⅓", "⅔", "1")[t], 13, "middle", SOFT)
    s.text(x0 + 1.5 * cw, y0 + 4 * ch + 34, "flow →   (vibration goes up)", 13, "middle", SOFT)
    s.text(8, 330, f"One box for everything: least slope {num(whole, 1)}, so refused.", 13)
    s.text(8, 350, "Twelve boxes: every slope is above 0, so the margin always", 13)
    s.text(8, 367, "grows with the vibration.", 13)
    return s


def softmax(q: float, v: float) -> tuple[float, float]:
    """The probabilities of "normal" and "alarm"."""
    n, a = map(float, relu_eval(NET, [F(q), F(v)]))
    p = 1 / (1 + math.exp(n - a))
    return 1 - p, p


def error_rate() -> Svg:
    data = items(7, 500)
    k = sum((softmax(q, v)[1] > 0.5) != bool(y) for q, v, y in data)
    n = len(data)

    def tail(p: float) -> float:
        return sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k + 1))

    s = Svg(330, "Exact binomial tail against the error rate")
    s.text(8, 20, f"Chance of at most {k} errors in {n} items", 14, bold=True)
    x0, x1, y0, y1 = 46, 424, 40, 266
    px = lambda p: x0 + (x1 - x0) * (p - 0.02) / 0.05    # noqa: E731
    py = lambda t: y1 - (y1 - y0) * t                    # noqa: E731
    for t in (0, 0.5, 1):
        s.line(x0, py(t), x1, py(t), GRID, 1)
        s.text(x0 - 6, py(t) + 5, f"{t:g}", 13, "end", SOFT)
    lo, hi = 0.0, 1.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if tail(mid) > 0.05 else (lo, mid)
    s.rect(px(hi), y0, x1 - px(hi), y1 - y0, "url(#h)", r=0)
    s.path([(px(0.02 + 0.0005 * i), py(tail(0.02 + 0.0005 * i))) for i in range(101)], BLUE, 3)
    s.line(x0, py(0.05), x1, py(0.05), INK, 1.5, "5 4")
    s.text(x0 + 6, py(0.05) - 6, "risk 5 %", 13)
    s.dot(px(hi), py(0.05), 6, INK)
    s.rect(px(hi) + 8, py(0.62), 118, 42, "#ffffff", r=3)
    s.text(px(hi) + 14, py(0.62) + 17, "rejected: above", 13)
    s.text(px(hi) + 14, py(0.62) + 34, f"{100 * hi:.2f} %", 14, bold=True)
    for p in (0.02, 0.03, 0.04, 0.05, 0.06, 0.07):
        s.text(px(p), y1 + 18, f"{100 * p:.0f} %", 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "true error rate", 13, "middle", SOFT)
    s.text(8, 325, f"Observed: {k} of {n} = {100 * k / n:.1f} %.", 13)
    return s


def conformal() -> Svg:
    scores = sorted(round(1 - softmax(q, v)[y], 4) for q, v, y in items(8, 200))
    s = Svg(330, "Sorted calibration scores and the threshold of rank 191")
    s.text(8, 20, "200 calibration scores, sorted", 14, bold=True)
    x0, x1, y0, y1 = 46, 424, 40, 266
    px = lambda i: x0 + (x1 - x0) * i / len(scores)    # noqa: E731
    py = lambda t: y1 - (y1 - y0) * t                  # noqa: E731
    th = float(conformal_threshold(scores, F(1, 20)))
    s.rect(px(190.5), y0, x1 - px(190.5), y1 - y0, "url(#h)", r=0)
    for t in (0, 0.5, 1):
        s.line(x0, py(t), x1, py(t), GRID, 1)
        s.text(x0 - 6, py(t) + 5, f"{t:g}", 13, "end", SOFT)
    pts = [(x0, py(0))]
    for i, v in enumerate(scores):
        pts += [(px(i), py(v)), (px(i + 1), py(v))]
    s.path(pts, BLUE, 3)
    s.line(x0, py(th), px(191), py(th), INK, 1.5, "5 4")
    s.dot(px(190.5), py(th), 6, INK)
    s.text(x0 + 8, py(th) - 24, "threshold: score of rank 191", 13)
    s.text(x0 + 8, py(th) - 7, f"= {th:.4f}", 14, bold=True)
    for r in (1, 100, 191):
        s.text(px(r), y1 + 18, str(r), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "rank", 13, "middle", SOFT)
    s.text(8, 325, "191 = ⌈(200 + 1) × 0.95⌉. Hatched: the scores left out.", 13)
    return s


def loop() -> Svg:
    """The regions of examples/python/neural_pendulum.py and motions simulated from their edge, with
    errors drawn at each step within their bounds."""
    path = HERE.parents[1] / "examples" / "certificates" / "valid_neural_loop_pendulum.json"
    c = json.loads(path.read_text(encoding="utf-8"))

    def fl(v):
        return [fl(a) for a in v] if isinstance(v, list) else float(F(str(v)))

    A, B, T = fl(c["A"]), fl(c["B"]), fl(c["basis"])
    layers = [fl(o["weights"]) if o["op"] == "dense" else None for o in c["nodes"]]
    W, V, E = fl(c["disturbance"]), fl(c["commandError"]), fl(c["measurementError"])
    rng = random.Random(3)

    def net(x):
        for w in layers:
            x = ([math.tanh(a) for a in x] if w is None
                 else [sum(a * b for a, b in zip(row, x)) for row in w])
        return x[0]

    def state(z):
        return [sum(a * b for a, b in zip(row, z)) for row in T]

    def at(x):                          # degrees and rad/s, on the page
        return 230 + 22 * math.degrees(x[0]), 185 - 150 * x[1]

    s = Svg(398, "Proved regions of the pendulum, and simulated motions")
    s.text(8, 18, "Speed (rad/s) against angle (degrees)", 14, bold=True)
    for a in (-6, -3, 0, 3, 6):
        x = at([math.radians(a), 0])[0]
        s.line(x, 30, x, 340, GRID, 1)
        s.text(x, 356, num(a, 0), 13, "middle", SOFT)
    for w in (-0.8, -0.4, 0, 0.4, 0.8):
        y = at([0, w])[1]
        s.line(52, y, 408, y, GRID, 1)
        s.text(46, y + 5, num(w, 1), 13, "end", SOFT)
    regions = [(fl(r["low"]), fl(r["high"])) for r in c["regions"]]
    for k, (lo, hi) in enumerate(regions):
        ring = [at(state(z)) for z in ((lo[0], lo[1]), (hi[0], lo[1]), (hi[0], hi[1]),
                                       (lo[0], hi[1]))]
        last = k == len(regions) - 1
        s.path(ring, BLUE if k == 0 or last else "#9dbfe3", 2.4 if k == 0 or last else 0.8,
               PALE if last else "none", close=True)
    lo, hi = regions[0]
    for z in ((lo[0], hi[1]), (hi[0], hi[1]), (hi[0], 0.0), (0.0, lo[1])):
        x, pts = state(z), []
        for _ in range(60):
            pts.append(at(x))
            w, v, e = ([rng.uniform(-b, b) for b in bs] for bs in (W, V, E))
            u = net([a + b for a, b in zip(x, e)]) + v[0]
            x = [sum(a * b for a, b in zip(A[i], x)) + B[i][0] * u + w[i] for i in range(2)]
        s.path(pts, ORANGE, 1.6)
        s.dot(*pts[0], 4, ORANGE)
    s.line(20, 382, 44, 382, BLUE, 2.4)
    s.text(50, 387, "first and last region", 13)
    s.line(220, 382, 244, 382, ORANGE, 1.6)
    s.text(250, 387, "simulated motions", 13)
    return s


def chooser() -> Svg:
    s = Svg(818, "Which check answers which question")
    rows = [("Do the outputs stay in a range?", "relu-bounds, net-graph-bounds"),
            ("Intervals too loose? A linear claim?", "relu-proof"),
            ("The same for a convolutional network?", "net-graph-proof"),
            ("Is the property a VNN-LIB file?", "vnnlib-proof"),
            ("Does it respect a trend? How sensitive?", "net-graph-slopes"),
            ("Does the float version agree?", "relu-float-gap, …-float-bounds"),
            ("Does the int8 version agree?", "quantized-net-gap, …-net-bounds"),
            ("Does the claim hold on the device?", "relu-deployed, net-graph-deployed"),
            ("Pruned, rounded, fused: the same?", "relu-equivalence"),
            ("Is the machine that it steers safe?", "neural-loop"),
            ("How often is it wrong?", "error-rate-bound"),
            ("Too large to prove. A safe radius?", "smoothing-radius"),
            ("When should it say “I don’t know”?", "conformal-coverage")]
    heads = {0: "The function", 5: "The deployed version", 10: "The data"}
    y = 6
    for i, (q, k) in enumerate(rows):
        if i in heads:
            s.text(8, y + 15, heads[i], 14, fill=SOFT, bold=True)
            y += 22
        s.rect(8, y, 424, 50, PALE, BLUE, r=6)
        s.text(20, y + 20, q, 14, bold=True)
        s.text(20, y + 40, "→ " + k, 13, mono=True)
        y += 57
    return s


FIGURES = {"pipeline": pipeline, "claims": layers_of_claims, "pump-map": pump_map,
           "toy-net": toy_net, "triangle": triangle, "toy-bounds": toy_bounds, "tree": tree,
           "splits": splits, "budget": budget, "slopes": slopes, "error-rate": error_rate,
           "conformal": conformal, "loop": loop, "chooser": chooser}


def main() -> int:
    stale = []
    for name, draw in FIGURES.items():
        path, svg = HERE / f"{name}.svg", draw().out()
        if "--check" in sys.argv:
            if not path.exists() or path.read_text(encoding="utf-8") != svg:
                stale.append(path.name)
        else:
            path.write_text(svg, encoding="utf-8")
    print("figures: " + ("out of date: " + ", ".join(stale) if stale else f"{len(FIGURES)} OK"))
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())

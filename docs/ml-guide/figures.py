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
            lo, hi = (lo, mid) if relu_eval(MARGIN, [q, mid])[0] < 0 else (mid, hi)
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
    rows = [("ranges, one pass", F(relu_bounds(TOY, [-1, -1], [1, 1], [1, 1])[1][0]))]
    rows += [(f"{k} × {k} cells", F(relu_bounds(TOY, [-1, -1], [1, 1], [k, k])[1][0]))
             for k in (2, 4, 8)]
    rows += [("lines, no split", F(3)), ("proof tree, 3 leaves", F(2))]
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
    vals = [float(relu_bounds(MARGIN, *BOX, [k, 4])[0][0]) for k in ks]
    s = Svg(336, "Proved least margin of the pump monitor against the number of cells")
    s.text(8, 20, "Proved least margin “normal − alarm”", 14, bold=True)
    x0, x1, y0, y1, lo, hi = 46, 420, 44, 276, -10, 2
    px = lambda i: x0 + 16 + (x1 - x0 - 32) * i / (len(ks) - 1)    # noqa: E731
    py = lambda v: y1 - (y1 - y0) * (v - lo) / (hi - lo)           # noqa: E731
    s.rect(x0, py(hi), x1 - x0, py(0) - py(hi), PALE, r=0)
    for v in range(-10, 3, 2):
        s.line(x0, py(v), x1, py(v), INK if v == 0 else GRID, 1.5 if v == 0 else 1)
        s.text(x0 - 6, py(v) + 5, num(v, 0), 13, "end", SOFT)
    s.line(x0, py(0.8), x1, py(0.8), ORANGE, 2.5, "7 4")
    s.text(x0 + 6, py(0.8) - 6, "proof tree with 4 leaves: 0.8", 13)
    s.path([(px(i), py(v)) for i, v in enumerate(vals)], BLUE, 2.5)
    for i, (k, v) in enumerate(zip(ks, vals)):
        s.dot(px(i), py(v), 5)
        s.text(px(i), y1 + 18, str(4 * k), 13, "middle", SOFT)
        if i < 5:
            s.text(px(i) + 9, py(v) + 18, num(v, 1), 13)
    s.text((x0 + x1) / 2, y1 + 38, "number of cells (interval method)", 13, "middle", SOFT)
    s.text(8, 336, "Above 0: never an alarm in the box. Reached from 128 cells on.", 13, fill=SOFT)
    assert vals[4] < 0 < vals[5]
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
    whole = graph_slopes(nodes, [0, 0], [1, 1])[1][0][1]
    s = Svg(372, "Greatest slope of the margin with the vibration, on 12 boxes")
    s.text(8, 20, "Greatest slope of the margin with the vibration", 14, bold=True)
    x0, y0, cw, ch = 40, 32, 124, 60
    for i in range(3):
        for j in range(4):
            v = graph_slopes(nodes, [F(i, 3), F(j, 4)], [F(i + 1, 3), F(j + 1, 4)])[1][0][1]
            assert v < 0
            x, y = x0 + i * cw, y0 + (3 - j) * ch
            s.rect(x + 1, y + 1, cw - 2, ch - 2, PALE, BLUE, 1, 3)
            s.text(x + cw / 2, y + ch / 2 + 6, num(v, 1), 16, "middle", bold=True)
    for t in range(0, 5, 2):
        s.text(x0 - 6, y0 + 4 * ch - t * ch + 5, f"{t / 4:g}", 13, "end", SOFT)
    for t in range(4):
        s.text(x0 + t * cw, y0 + 4 * ch + 17, ("0", "⅓", "⅔", "1")[t], 13, "middle", SOFT)
    s.text(x0 + 1.5 * cw, y0 + 4 * ch + 34, "flow →   (vibration goes up)", 13, "middle", SOFT)
    s.text(8, 330, f"One box for everything: the slope may reach +{num(whole, 1)}: refused.", 13)
    s.text(8, 350, "Twelve boxes: every slope is below 0, so the margin always", 13)
    s.text(8, 367, "falls when the vibration rises.", 13)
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


def chooser(first: int, last: int) -> Svg:
    rows = [("Do the outputs stay in a range?", "relu-bounds, net-graph-bounds"),
            ("Intervals too loose? A linear claim?", "relu-proof"),
            ("The same for a convolutional network?", "net-graph-proof"),
            ("Only an ONNX and a VNN-LIB file?", "onnx-vnnlib-proof"),
            ("Does it respect a trend? How sensitive?", "net-graph-slopes"),
            ("Is the machine that it steers safe?", "neural-loop"),
            ("Is it a forest or a boosted model?", "tree-ensemble-proof"),
            ("Does the float version agree?", "relu-float-gap, …-float-bounds"),
            ("Does the claim hold on the device?", "relu-deployed, net-graph-deployed"),
            ("An int8 network?", "quantized-graph-proof, …-net-gap"),
            ("Pruned, rounded, fused: the same?", "relu-equivalence"),
            ("How often is it wrong?", "error-rate-bound"),
            ("Too large to prove. A safe radius?", "smoothing-radius"),
            ("When should it say “I don’t know”?", "conformal-coverage, …-groups"),
            ("How much loss on average?", "conformal-risk-control"),
            ("Is this input unusual?", "conformal-alarm"),
            ("Have the data changed?", "conformal-shift-monitor")]
    heads = {0: "The function", 7: "The deployed version", 11: "The data"}
    s = Svg(6 + 57 * (last - first) + 22 * sum(first <= h < last for h in heads) + 4,
            "Which check answers which question")
    y = 6
    for i, (q, k) in enumerate(rows):
        if not first <= i < last:
            continue
        if i in heads:
            s.text(8, y + 15, heads[i], 14, fill=SOFT, bold=True)
            y += 22
        s.rect(8, y, 424, 50, PALE, BLUE, r=6)
        s.text(20, y + 20, q, 14, bold=True)
        s.text(20, y + 40, "→ " + k, 13, mono=True)
        y += 57
    return s


def test_or_proof() -> Svg:
    s = Svg(262, "Tests look at points, a proof covers the whole set")
    rng = random.Random(4)
    for k, t in enumerate(("Tests", "Proof")):
        x = 8 + 218 * k
        s.text(x + 103, 18, t, 15, "middle", bold=True)
        s.rect(x, 28, 206, 170, PALE if k else "#ffffff", BLUE if k else SOFT, r=2)
        if k == 0:
            for _ in range(42):
                a, b = x + rng.uniform(10, 196), rng.uniform(38, 188)
                if math.hypot(a - (x + 146), b - 84) > 22:
                    s.dot(a, b, 3.5)
            s.add(f'<circle cx="{x + 146}" cy="84" r="14" fill="url(#h)" stroke="{ORANGE}" '
                  'stroke-width="1.5"/>')
        else:
            s.text(x + 103, 108, "every point", 15, "middle", bold=True)
            s.text(x + 103, 128, "of the set, at once", 14, "middle")
    s.text(8, 222, "Each frame is the set of allowed inputs. Dots: inputs tried.", 13)
    s.text(8, 241, "Hatched: inputs where the network goes wrong. No test fell", 13)
    s.text(8, 260, "there. A proof would fail here, and so it would warn us.", 13)
    return s


def neuron() -> Svg:
    s = Svg(228, "One neuron: a weighted sum, then ReLU")
    for y, n, v, w in ((60, "x₁", "1", "× 1"), (140, "x₂", "0.5", "× (−1)")):
        s.add(f'<circle cx="36" cy="{y}" r="22" fill="{PALE}" stroke="{BLUE}" '
              'stroke-width="1.5"/>')
        s.text(36, y + 5, n, 15, "middle", bold=True)
        s.text(36, y + 40, "= " + v, 14, "middle")
        s.line(58, y, 138, 100 + (y - 100) * 0.3, arrow=True)
        s.text(100, y + (-6 if y < 100 else 14), w, 14, "middle")
    s.box(140, 66, 128, 68, ["sum z", "1 − 0.5 = 0.5"], "#ffffff", INK, size=15)
    s.line(268, 100, 298, 100, arrow=True)
    s.box(300, 66, 132, 68, ["ReLU a", "max(0, 0.5) = 0.5"], size=15)
    s.text(220, 24, "inputs × weights, added up; then ReLU", 14, "middle", SOFT)
    s.text(8, 206, "ReLU keeps a positive number and replaces a negative one", 13)
    s.text(8, 224, "by 0. A bias, when there is one, is added to the sum.", 13)
    return s


def net_figure(title: str, labels, out: str, notes) -> Svg:
    """The toy network, with a label under each node."""
    s = Svg(262 + 18 * len(notes), title)
    for x, t in ((46, "inputs"), (168, "sums z"), (290, "after ReLU, a"), (398, "output")):
        s.text(x, 20, t, 13, "middle", SOFT)
    ys = (74, 178)
    for a in ys:
        for b, w in zip(ys, ("1", "1") if a == ys[0] else ("1", "−1")):
            s.line(68, a, 145, b, arrow=True)
            s.rect(81, a + (b - a) * 0.3 - 10, 20, 17, "#ffffff", r=2)
            s.text(91, a + (b - a) * 0.3 + 4, w, 13, "middle", SOFT)
        s.line(190, a, 267, a, arrow=True)
        s.line(312, a, 378, 126 + (a - 126) * 0.15, arrow=True)
    for x, n1, lab in zip((46, 168, 290), "xza", labels):
        for y, n, v in zip(ys, (n1 + "₁", n1 + "₂"), lab):
            s.add(f'<circle cx="{x}" cy="{y}" r="22" fill="{PALE}" stroke="{BLUE}" '
                  'stroke-width="1.5"/>')
            s.text(x, y + 5, n, 15, "middle", bold=True)
            s.text(x, y + 41, v, 14, "middle", bold=True)
    s.add(f'<circle cx="400" cy="126" r="22" fill="{PALE}" stroke="{BLUE}" stroke-width="1.5"/>')
    s.text(400, 131, "y", 15, "middle", bold=True)
    s.text(400, 167, out, 14, "middle", bold=True)
    for i, t in enumerate(notes):
        s.text(220, 254 + 18 * i, t, 13, "middle")
    return s


def toy_point() -> Svg:
    return net_figure("The tiny network at one input", (("1", "0.5"), ("1.5", "0.5"),
                                                        ("1.5", "0.5")), "2",
                      ("z₁ = x₁ + x₂,  z₂ = x₁ − x₂,  y = a₁ + a₂",))


def toy_net() -> Svg:
    return net_figure("Interval propagation through the tiny network",
                      (("[−1, 1]",) * 2, ("[−2, 2]",) * 2, ("[0, 2]",) * 2), "[0, 4]",
                      ("z₁ = 2 needs x₂ = 1, and z₂ = 2 needs x₂ = −1:",
                       "they never happen together, but the ranges do not know."))


def verdicts() -> Svg:
    s = Svg(334, "Proved range, true range and claim: three situations")
    k = lambda v: 40 + 90 * v    # noqa: E731
    rows = (("claim: y ≤ 4.25", 4.25, "Accepted: the proved range is below the claim."),
            ("claim: y ≤ 3", 3, "Refused, although true: the proved range is too wide."),
            ("claim: y ≤ 1", 1, "False: some input gives more than 1 (a counterexample)."))
    s.text(8, 18, "Two ranges and a claim", 14, bold=True)
    for i, (c, lim, t) in enumerate(rows):
        y = 40 + 84 * i
        at = k(lim)
        s.rect(k(0), y, k(4) - k(0), 16, "url(#h)", ORANGE, r=2)
        s.rect(k(0), y + 18, k(2) - k(0), 16, BLUE, r=2)
        s.line(at, y - 8, at, y + 40, INK, 3)
        s.text(at + (5 if i else -5), y - 8, c, 13, "start" if i else "end",
               bold=True)
        s.text(8, y + 54, t, 13)
    s.rect(12, 300, 22, 13, "url(#h)", ORANGE, r=2)
    s.text(40, 311, "proved range", 13)
    s.rect(150, 300, 22, 13, BLUE, r=2)
    s.text(178, 311, "true range", 13)
    s.line(280, 298, 280, 316, INK, 3)
    s.text(288, 311, "limit in the claim", 13)
    s.text(8, 334, "The proved range always contains the true one.", 13, fill=SOFT)
    return s


def cells() -> Svg:
    s = Svg(276, "The box of the tiny network cut into four cells")
    s.text(8, 18, "Largest y proved in each cell", 14, bold=True)
    x0, y0, c = 40, 32, 100
    for i in range(2):
        for j in range(2):
            lo = [F(i - 1), F(j - 1)]
            v = relu_bounds(TOY, lo, [a + 1 for a in lo], [1, 1])[1][0]
            x, y = x0 + c * i, y0 + c * (1 - j)
            s.rect(x + 1, y + 1, c - 2, c - 2, PALE, BLUE, r=2)
            s.text(x + c / 2, y + c / 2 + 6, f"y ≤ {float(v):g}", 16, "middle", bold=True)
    for t in range(3):
        s.text(x0 + c * t, y0 + 2 * c + 17, num(t - 1, 0), 13, "middle", SOFT)
        s.text(x0 - 6, y0 + 2 * c - c * t + 5, num(t - 1, 0), 13, "end", SOFT)
    s.text(x0 + c, y0 + 2 * c + 35, "x₁ →   (x₂ goes up)", 13, "middle", SOFT)
    for i, t in enumerate(("One pass over the", "whole box: y ≤ 4.", "", "Four cells: the worst",
                           "cell gives y ≤ 3.", "", "Every input is in some", "cell, so y ≤ 3 holds",
                           "everywhere.")):
        s.text(262, 62 + 20 * i, t, 14)
    return s


def relu_lines() -> Svg:
    s = Svg(290, "A line above and a line below the ReLU on the range from −2 to 2")
    cx, cy, k = 170, 220, 72
    px, py = (lambda z: cx + k * z), (lambda a: cy - k * a)
    s.path([(px(-2), py(0)), (px(0), py(0)), (px(2), py(2))], ORANGE, 1, "url(#h)", close=True)
    s.line(px(-2.2), cy, px(2.3), cy, SOFT, 1)
    s.line(cx, cy + 6, cx, py(2.4), SOFT, 1)
    s.path([(px(-2), py(0)), (px(0), py(0)), (px(2), py(2))], BLUE, 4.5)
    s.path([(px(-2), py(0)), (px(2), py(2))], INK, 2.5, dash="8 4")
    s.path([(px(-2), py(-0.5)), (px(2), py(0.5))], INK, 1.5, dash="2 4")
    for z in (-2, 0, 2):
        s.text(px(z) - (16 if z == -2 else 0), cy + 20, num(z, 0), 13, "middle", SOFT)
    s.text(px(2.3) + 4, cy + 5, "z", 14)
    s.text(cx + 8, py(2.4) + 8, "a", 14)
    s.text(8, 40, "upper line:", 14, bold=True)
    s.text(8, 60, "a ≤ (z + 2) / 2", 14)
    s.text(px(2) + 8, py(2) + 6, "ReLU (blue)", 13)
    s.text(px(2) + 8, py(0.5) + 6, "a lower line:", 14, bold=True)
    s.text(px(2) + 8, py(0.5) + 25, "a ≥ z / 4", 14)
    s.text(8, 290, "Any slope from 0 to 1 gives a valid lower line through 0.", 13)
    return s


def backward() -> Svg:
    rows = [("y", "= a₁ + a₂", "the output"),
            ("a", "≤ (z₁ + 2)/2 + (z₂ + 2)/2", "one line above each ReLU"),
            ("z", "= (z₁ + z₂)/2 + 2", "the same, tidied up"),
            ("x", "= (x₁ + x₂ + x₁ − x₂)/2 + 2", "put in z₁ and z₂"),
            ("x", "= x₁ + 2", "x₂ has cancelled!"),
            ("", "≤ 1 + 2 = 3", "the largest x₁ is 1")]
    s = Svg(34 + 56 * len(rows), "Going back from the output to the inputs of the tiny network")
    s.text(8, 18, "From the output back to the inputs", 14, bold=True)
    for i, (_, f, why) in enumerate(rows):
        y = 30 + 56 * i
        end = i == len(rows) - 1
        s.rect(40, y, 230, 38, PALE if i in (4, 5) else "#ffffff", BLUE if i in (4, 5) else INK,
               r=6)
        s.text(52, y + 25, f, 15, bold=end)
        s.text(280, y + 25, why, 13, fill=SOFT)
        if i == 0:
            s.text(28, y + 25, "y", 16, "end", bold=True)
        if not end:
            s.line(155, y + 38, 155, y + 54, arrow=True)
    return s


def residual() -> Svg:
    s = Svg(218, "A residual connection: the same value along two paths")
    s.box(8, 66, 74, 46, ["x", "[−1, 1]"])
    s.box(170, 14, 100, 46, ["copy: x", "[−1, 1]"], "#ffffff", INK)
    s.box(170, 118, 100, 46, ["× (−1): −x", "[−1, 1]"], "#ffffff", INK)
    s.box(346, 66, 86, 46, ["sum y", "x − x = 0"])
    s.line(82, 84, 168, 40, arrow=True)
    s.line(82, 94, 168, 138, arrow=True)
    s.line(270, 40, 344, 82, arrow=True)
    s.line(270, 138, 344, 96, arrow=True)
    s.text(8, 192, "Forward, with ranges: [−1, 1] + [−1, 1] = [−2, 2].", 13)
    s.text(8, 212, "Backward, with coefficients: 1 · x − 1 · x = 0. Exact.", 13, bold=True)
    return s


def tanh_lines() -> Svg:
    s = Svg(300, "The two lines that hold tanh between −1 and 1")
    cx, cy, k, t1 = 220, 134, 100, math.tanh(1)
    px, py = (lambda z: cx + 1.6 * k * z), (lambda a: cy - 1.15 * k * a)
    d = 0.63
    g = max(math.tanh(-1 + i / 500) - d * (-1 + i / 500) for i in range(1001)) + 0.002
    s.rect(px(-1), py(t1), px(1) - px(-1), py(-t1) - py(t1), "none", ORANGE, 1.5, 0, "6 4")
    s.path([(px(-1), py(-d - g)), (px(1), py(d - g)), (px(1), py(d + g)), (px(-1), py(-d + g))],
           INK, 1.5, PALE, close=True)
    s.line(px(-1.15), cy, px(1.15), cy, SOFT, 1)
    s.line(cx, py(1), cx, py(-1), SOFT, 1)
    s.path([(px(-1 + i / 40), py(math.tanh(-1 + i / 40))) for i in range(81)], BLUE, 4)
    s.text(px(-1), py(-1) + 20, "z = −1", 13, "middle", SOFT)
    s.text(px(1), py(-1) + 20, "z = 1", 13, "middle", SOFT)
    s.line(12, 282, 38, 282, BLUE, 4)
    s.text(44, 287, "tanh", 13)
    s.rect(96, 275, 26, 13, PALE, INK, r=0)
    s.text(128, 287, "between two lines", 13)
    s.rect(262, 275, 26, 13, "none", ORANGE, 1.5, 0, "6 4")
    s.text(294, 287, "range only", 13)
    return s


def rounding() -> Svg:
    s = Svg(246, "The proved margin must be larger than the gap of the device")
    k = lambda v: 40 + 250 * v    # noqa: E731
    s.text(8, 18, "Margin “normal − alarm”", 14, bold=True)
    s.line(20, 92, 426, 92, SOFT, 1.5, arrow=True)
    s.rect(20, 74, k(0) - 20, 36, "url(#h)", r=0)
    for v, t in ((0, "0"), (0.8, "0.8")):
        s.line(k(v), 66, k(v), 118, INK, 2.5)
        s.text(k(v), 136, t, 14, "middle", bold=True)
    s.rect(k(0.8), 78, 426 - k(0.8) - 14, 28, PALE, BLUE, r=2)
    s.text(k(0.8) + 8, 52, "exact network:", 13)
    s.text(k(0.8) + 8, 68, "always here", 13)
    s.text(20, 62, "alarm", 13)
    s.line(k(0.8), 166, k(0.8 - 0.17), 166, BLUE, 2, arrow=True)
    s.text(8, 171, "binary16, gap 0.17", 13)
    s.line(k(0.8), 196, 22, 196, ORANGE, 2, arrow=True)
    s.text(k(0.8) + 8, 171, "still above 0  ✓", 13)
    s.text(k(0.8) + 8, 201, "may cross 0  ✗", 13)
    s.text(8, 218, "bfloat16, gap 1.44 (the arrow goes further than the page)", 13)
    s.text(8, 243, "Rounding may move the margin by at most the gap.", 13, fill=SOFT)
    return s


def quantise() -> Svg:
    s = Svg(296, "Real numbers replaced by steps")
    s.text(8, 18, "Real value → stored integer × scale", 14, bold=True)
    x0, y0, w, n = 40, 250, 270, 8
    st = w / n
    s.line(x0, y0, x0 + w + 16, y0, SOFT, 1.5, arrow=True)
    s.line(x0, y0, x0, 28, SOFT, 1.5, arrow=True)
    s.line(x0, y0, x0 + 210, y0 - 210, SOFT, 1.5, "5 4")
    for i in range(7):
        a = max(0, i - 0.5) * st * 210 / 236
        b = min((i + 0.5) * st * 210 / 236, 210)
        y = y0 - i * st * 210 / 236
        s.line(x0 + a, y, x0 + b, y, BLUE, 4)
        s.text(x0 - 6, y + 5, str(i), 13, "end", SOFT)
    top = y0 - 6 * st * 210 / 236
    s.line(x0 + 6.5 * st * 210 / 236, top, x0 + w, top, ORANGE, 4)
    for i, t in enumerate(("dashed: exact", "blue: stored", "orange: too large,", "cut to the largest",
                           "stored number")):
        s.text(322, 70 + 20 * i, t, 13)
    s.text(x0 + w / 2, 272, "real value", 13, "middle", SOFT)
    s.text(8, 294, "The error is at most half a step, except where it is cut.", 13)
    return s


def answer_sets() -> Svg:
    q = {r: float(conformal_threshold([round(1 - softmax(a, v)[y], 4)
                                       for a, v, y in items(8, 200)], r))
         for r in (F(1, 20), F(1, 100))}
    s = Svg(250, "The set of answers against the probability of an alarm")
    k = lambda p: 20 + 400 * p    # noqa: E731
    s.text(8, 18, "Answer given, by the network's probability of “alarm”", 14, bold=True)
    for i, (r, t) in enumerate(q.items()):
        y = 56 + 84 * i
        s.text(8, y - 8, f"risk {float(r):.0%}, threshold {t:.2f}", 13, bold=True)
        lo, hi = min(t, 1 - t), max(t, 1 - t)
        s.rect(k(0), y, k(lo) - k(0), 34, PALE, BLUE, r=2)
        s.rect(k(hi), y, k(1) - k(hi), 34, "#ffffff", INK, r=2)
        s.rect(k(lo), y, k(hi) - k(lo), 34, "url(#h)", ORANGE, r=2)
        s.text((k(0) + k(lo)) / 2, y + 22, "{normal}", 14, "middle", bold=True)
        s.text((k(hi) + k(1)) / 2, y + 22, "{alarm}", 14, "middle", bold=True)
        if t > 0.5:
            s.rect((k(lo) + k(hi)) / 2 - 52, y + 6, 104, 22, "#ffffff", r=3)
            s.text((k(lo) + k(hi)) / 2, y + 22, "both: ask", 14, "middle", bold=True)
        else:
            s.text((k(lo) + k(hi)) / 2, y + 50, "no answer", 13, "middle")
    for v in (0, 0.5, 1):
        s.text(k(v), 194, f"{v:g}", 13, "middle", SOFT)
    s.text(8, 222, "An answer stays in the set when its own score, 1 − probability,", 13)
    s.text(8, 240, "is at most the threshold.", 13)
    return s


def noise() -> Svg:
    sigma, r, p = 0.25, 0.4, 0.98898
    z = 0.0
    lo, hi = 0.0, 5.0
    for _ in range(60):
        z = (lo + hi) / 2
        lo, hi = (z, hi) if 0.5 * (1 + math.erf(z / math.sqrt(2))) < p else (lo, z)
    edge = z * sigma
    s = Svg(300, "Noise around an input, and around a shifted input")
    s.text(8, 18, "Worst case: the other class begins at the line", 14, bold=True)
    px = lambda x: 130 + 165 * x    # noqa: E731
    left = 1 - 0.5 * (1 + math.erf((edge - r) / sigma / math.sqrt(2)))
    for i, (m, t) in enumerate(((0.0, f"noise around the input: {100 * (1 - p):.1f} % beyond"),
                                (r, f"shifted by {r:g}: {100 * left:.0f} % beyond"))):
        base = 130 + 126 * i
        f = lambda x: base - 78 * math.exp(-((x - m) / sigma) ** 2 / 2)    # noqa: E731,B023
        xs = [m - 0.66 + 0.02 * j for j in range(73)]
        s.path([(px(edge), base)] + [(px(x), f(x)) for x in xs if x > edge]
               + [(px(xs[-1]), base)], ORANGE, 1, "url(#h)", close=True)
        s.path([(px(x), f(x)) for x in xs], BLUE, 3)
        s.line(20, base, 425, base, SOFT, 1)
        s.line(px(m), base, px(m), base + 6, INK, 2)
        s.line(px(edge), base - 84, px(edge), base + 4, INK, 2.5)
        s.text(20, base + 21, t, 13)
    s.text(8, 302, "Below one half beyond the line, the class still wins.", 13)
    return s


def chain() -> Svg:
    # The regions printed in the guide, which scripts/check_ml_guide.py --run computes again
    # (their search needs numpy, and this script does not).
    guide = (HERE.parent / "machine-learning.md").read_text(encoding="utf-8")
    line = next(t for t in guide.splitlines() if t.startswith("1.00 → "))
    regions = [([-float(v)], [float(v)]) for v in line.split(" → ")]
    s = Svg(66 + 24 * len(regions), "Each region is sent into the next one")
    s.text(8, 18, "Where the state can be, step after step", 14, bold=True)
    k = lambda v: 212 + 160 * float(v)    # noqa: E731
    for i, (lo, hi) in enumerate(regions):
        y = 34 + 24 * i
        last = i == len(regions) - 1
        s.rect(k(lo[0]), y, k(hi[0]) - k(lo[0]), 16, BLUE if last else PALE, BLUE, r=2)
        s.text(8, y + 13, "start" if i == 0 else f"{i}", 13, fill=SOFT)
        s.text(432, y + 13, f"±{float(hi[0]):.2f}", 13, "end")
    y = 34 + 24 * len(regions)
    s.text(8, y + 20, "The last region is sent into itself: the state never leaves it.", 13)
    return s


def cnn() -> Svg:
    s = Svg(470, "The small convolutional network as a graph of operations")
    rows = [("image", "36 pixels"), ("conv2d, scale, relu", "2 pictures of 6 × 6"),
            ("conv2d", "2 pictures of 6 × 6"), ("add", "the two paths together"),
            ("relu, maxpool2d", "keep the largest of each 2 × 2"),
            ("dense", "3 scores, one for each class")]
    y = [8 + 78 * i for i in range(len(rows))]
    for i, (a, b) in enumerate(rows):
        s.box(90, y[i], 260, 50, [a, b], PALE if a == "add" else "#ffffff",
              BLUE if a == "add" else INK)
        if i:
            s.line(220, y[i] - 28, 220, y[i] - 2, arrow=True)
    s.path([(350, y[1] + 25), (396, y[1] + 25), (396, y[3] + 25)], INK, 1.5)
    s.line(396, y[3] + 25, 352, y[3] + 25, arrow=True)
    s.text(402, y[2] + 30, "skip", 13, fill=SOFT)
    return s


def chord() -> Svg:
    s = Svg(262, "The slope of a chord, for a ReLU")
    cx, cy, k = 150, 200, 74
    px, py = (lambda z: cx + k * z), (lambda a: cy - k * a)
    s.line(px(-1.8), cy, px(2.3), cy, SOFT, 1)
    s.line(cx, cy + 6, cx, py(2.2), SOFT, 1)
    s.path([(px(-1.8), py(0)), (px(0), py(0)), (px(2.1), py(2.1))], BLUE, 4)
    for a, b, t, tx, ty in ((-1, 1.5, "slope 0.6", 0.5, 1.02), ):
        s.line(px(a), py(max(0, a)), px(b), py(max(0, b)), INK, 2.5, "7 4")
        s.dot(px(a), py(max(0, a)), 5, INK)
        s.dot(px(b), py(max(0, b)), 5, INK)
        s.text(px(tx) - 14, py(ty), t, 14, "end", bold=True)
    s.text(px(-1), cy + 20, "x", 14, "middle")
    s.text(px(1.5), cy + 20, "y", 14, "middle")
    for i, t in enumerate(("Both left of 0:", "slope 0.", "Both right of 0:", "slope 1.",
                           "One on each side:", "between 0 and 1.")):
        s.text(px(2.3), 60 + 20 * i + 6 * (i // 2), t, 13, bold=i % 2 == 1)
    s.text(8, 250, "The dashed chord joins two points of the graph of ReLU.", 13, fill=SOFT)
    return s


def family() -> Svg:
    groups = (("The network as a function", ("relu-bounds", "relu-proof", "vnnlib-proof",
                                             "net-graph-bounds", "net-graph-proof",
                                             "net-graph-slopes", "onnx-vnnlib-proof",
                                             "neural-loop", "tree-ensemble-proof")),
              ("The network as it runs", ("relu-float-bounds", "relu-float-gap",
                                          "net-graph-float-bounds", "relu-deployed",
                                          "net-graph-deployed", "quantized-net-bounds",
                                          "quantized-net-gap", "quantized-graph-proof",
                                          "relu-equivalence")),
              ("The network on data", ("error-rate-bound", "conformal-coverage",
                                       "conformal-groups", "conformal-risk-control",
                                       "conformal-alarm", "conformal-shift-monitor",
                                       "smoothing-radius")))
    assert sum(len(g) for _, g in groups) == 25
    s = Svg(454, "The twenty-five checks on machine learning, in three groups")
    y = 4
    for t, names in groups:
        rows = (len(names) + 1) // 2
        s.rect(4, y, 432, 32 + 22 * rows, PALE, BLUE, r=6)
        s.text(16, y + 21, t, 15, bold=True)
        for i, n in enumerate(names):
            s.text(16 + 212 * (i % 2), y + 43 + 22 * (i // 2), n, 14, mono=True)
        y += 42 + 22 * rows
    return s


def coverage() -> Svg:
    rows = (("Plain layers, ReLU", "yes", "yes", "yes"),
            ("Convolutions, pooling", "yes", "yes", "yes"),
            ("Residual connections", "yes", "yes", "yes"),
            ("Sigmoid, tanh, softmax", "yes", "yes¹", "no"),
            ("Attention", "small", "small¹", "no"), ("Decision trees", "yes", "yes", "no"),
            ("Recurrent networks", "no", "no", "no"))
    s = Svg(68 + 40 * len(rows), "Which networks can be proved, in which arithmetic")
    for i, t in enumerate(("exact", "rounded", "integers")):
        s.text(222 + 84 * i, 20, t, 14, "middle", bold=True)
    for j, (name, *cells_) in enumerate(rows):
        y = 30 + 40 * j
        s.text(4, y + 24, name, 14)
        for i, v in enumerate(cells_):
            fill, st = ((PALE, BLUE) if v.startswith("yes") else ("url(#h)", ORANGE)
                        if v.startswith("small") else ("#ffffff", GRID))
            s.rect(182 + 84 * i, y, 80, 36, fill, st, r=4)
            if v.startswith("small"):
                s.rect(194 + 84 * i, y + 8, 56, 20, "#ffffff", r=3)
            s.text(222 + 84 * i, y + 23, v, 14, "middle", INK if v != "no" else SOFT,
                   bold=v.startswith("yes"))
    y = 46 + 40 * len(rows)
    s.text(4, y + 4, "small: small blocks only.  ¹ accuracy of the library stated", 13, fill=SOFT)
    return s


def effort() -> Svg:
    rows = (("pump, 8 neurons", 0.1, 0.01), ("2 × 50 neurons", 0.1, 0.1),
            ("4 × 50, digits", 1.3, 0.6), ("4 × 200, digits", 3, 3), ("6 × 256, digits", 8, 12),
            ("convolutions, 1,792", 4, 9))
    s = Svg(94 + 42 * len(rows), "Time to search and to check, by network")
    x = lambda t: 152 + 78 * (math.log10(t) + 2)    # noqa: E731
    bottom = 40 + 42 * len(rows)
    s.text(8, 18, "Seconds for one property (each step: 10 times more)", 14, bold=True)
    for t in (0.01, 0.1, 1, 10):
        s.line(x(t), 32, x(t), bottom, GRID, 1)
        s.text(x(t), bottom + 17, f"{t:g}", 13, "middle", SOFT)
    for i, (n, a, b) in enumerate(rows):
        y = 56 + 42 * i
        s.text(142, y + 5, n, 13, "end")
        s.line(x(min(a, b)), y, x(max(a, b)), y, SOFT, 1.5)
        s.rect(x(a) - 6, y - 6, 12, 12, "#ffffff", ORANGE, 2.5, 0)
        s.dot(x(b), y, 6 if a != b else 4)
    s.rect(120, bottom + 30, 12, 12, "#ffffff", ORANGE, 2.5, 0)
    s.text(140, bottom + 41, "search", 13)
    s.dot(216, bottom + 36, 6)
    s.text(228, bottom + 41, "check", 13)
    return s


def workflow() -> Svg:
    s = Svg(376, "Certificates in a project")
    rows = (("1  Train", "with your usual tools"),
            ("2  Write certificates", "in Python, or any language"),
            ("3  Check them", "englib-check, at every change"),
            ("4  Keep the report", "with the model, for reviews"))
    for i, r in enumerate(rows):
        s.box(84, 8 + 94 * i, 272, 60, r, PALE if i == 2 else "#ffffff", BLUE if i == 2 else INK,
              size=15)
        if i:
            s.line(220, 8 + 94 * i - 34, 220, 8 + 94 * i - 2, arrow=True)
    s.path([(84, 226), (36, 226), (36, 38)], ORANGE, 2, dash="6 4")
    s.line(36, 38, 82, 38, ORANGE, 2, "6 4", True)
    s.text(8, 246, "refused", 14, bold=True)
    return s


def next_steps() -> Svg:
    s = Svg(336, "One building block opens four applications")
    s.box(90, 8, 260, 60, ["Lines for a product", "of two unknown numbers: done"], size=16)
    items = (("Attention", "a small block: done", True),
             ("Nonlinear machines", "small ones: done", True),
             ("Power networks", "next", False), ("Models of physics", "next", False))
    for i, (a, b, done) in enumerate(items):
        x, y = 8 + 216 * (i % 2), 128 + 92 * (i // 2)
        s.box(x, y, 208, 62, [a, b], PALE if done else "#ffffff", BLUE if done else INK,
              "" if done else "6 4")
    s.line(160, 68, 112, 126, arrow=True)
    s.line(280, 68, 328, 126, arrow=True)
    s.path([(220, 68), (220, 205)], INK, 1.5)
    s.line(220, 205, 190, 219, arrow=True)
    s.line(220, 205, 250, 219, arrow=True)
    s.text(220, 312, "Solid: proved on small examples. Dashed: still to do.", 13, "middle")
    return s


def trees() -> Svg:
    """The three trees of the guide's example, and the leaves that the box reaches."""
    s = Svg(352, "Three decision trees, and the leaves that a box of inputs can reach")
    s.text(8, 18, "Box: any flow, vibration at most 0.3", 14, bold=True)
    models = (("vibration", "0.35", "−2", "vibration", "0.6", "1", "2", (1, 0, 0)),
              ("flow", "0.2", "−0.5", "flow", "0.8", "0.5", "−0.5", (1, 1, 1)),
              ("vibration", "0.25", "−0.5", "flow", "0.5", "0.25", "0.5", (1, 1, 1)))
    best = ("−2", "0.5", "0.5")
    for i, (q1, t1, l1, q2, t2, l2, l3, reach) in enumerate(models):
        x = 4 + 146 * i
        s.rect(x, 30, 140, 226, "#ffffff", GRID, r=6)
        s.text(x + 70, 50, q1, 13, "middle")
        s.text(x + 70, 68, f"below {t1}?", 13, "middle", bold=True)
        s.line(x + 48, 74, x + 28, 100, SOFT, 1.5)
        s.line(x + 88, 74, x + 98, 100, SOFT, 1.5)
        s.text(x + 8, 90, "yes", 13, fill=SOFT)
        s.text(x + 104, 92, "no", 13, fill=SOFT)
        s.text(x + 96, 118, q2, 13, "middle")
        s.text(x + 90, 136, f"below {t2}?", 13, "middle", bold=True)
        s.line(x + 76, 142, x + 58, 174, SOFT, 1.5)
        s.line(x + 106, 142, x + 114, 174, SOFT, 1.5)
        for cx, cy, v, ok in ((x + 26, 118, l1, reach[0]), (x + 54, 192, l2, reach[1]),
                              (x + 112, 192, l3, reach[2])):
            s.rect(cx - 23, cy - 17, 46, 30, PALE if ok else "url(#h)", BLUE if ok else ORANGE, r=5)
            if not ok:
                s.rect(cx - 13, cy - 11, 26, 18, "#ffffff", r=2)
            s.text(cx, cy + 4, v, 14, "middle", bold=bool(ok))
        s.text(x + 70, 244, f"largest: {best[i]}", 14, "middle", bold=True)
    s.text(8, 284, "Sum of the largest: −2 + 0.5 + 0.5 = −1. Below 0: no alarm.", 14, bold=True)
    s.rect(8, 300, 22, 15, PALE, BLUE, r=3)
    s.text(36, 312, "a leaf that the box can reach", 13)
    s.rect(232, 300, 22, 15, "url(#h)", ORANGE, r=3)
    s.text(260, 312, "a leaf out of reach", 13)
    s.text(8, 342, "In the first tree, the vibration is always below 0.35.", 13, fill=SOFT)
    return s


def wealth() -> Svg:
    from englib_cert import ShiftMonitor
    rng = random.Random(20)

    def score(shift=0.0):
        return F(round(1000 * rng.gauss(0.3 + shift, 0.1)), 1000)

    before = [score() for _ in range(80)]
    log = [score() for _ in range(30)] + [score(0.15) for _ in range(60)]
    m = ShiftMonitor(risk=F(1, 100), reference=before, reference_ties=range(80))
    money = [1.0]
    for i, v in enumerate(log):
        done = m.update(v, 80 + i)
        money.append(float(m.wealth))
        if done:
            break
    s = Svg(330, "The wealth of the player on the ranks of the scores")
    s.text(8, 18, "Money of the player (each step: 10 times more)", 14, bold=True)
    x0, x1, y0, y1, n = 50, 424, 34, 262, 60
    px = lambda i: x0 + (x1 - x0) * i / n                            # noqa: E731
    py = lambda v: y1 - (y1 - y0) * (math.log10(v) + 1) / 3.5        # noqa: E731
    s.rect(px(30), y0, x1 - px(30), y1 - y0, PALE, r=0)
    for v in (0.1, 1, 10, 100):
        s.line(x0, py(v), x1, py(v), GRID, 1)
        s.text(x0 - 6, py(v) + 5, f"{v:g}", 13, "end", SOFT)
    s.line(x0, py(100), x1, py(100), ORANGE, 2.5, "7 4")
    s.text(x0 + 6, py(100) - 7, "alarm at 100: risk 1 %", 13)
    s.path([(px(i), py(v)) for i, v in enumerate(money)], BLUE, 3)
    s.dot(px(len(money) - 1), py(money[-1]), 6, INK)
    s.text(px(len(money) - 1) - 12, py(money[-1]) + 24, f"item {len(money) - 1}", 14, "end",
           bold=True)
    s.text(px(15), y1 - 8, "nothing has changed", 13, "middle")
    s.text(px(45), y1 - 8, "scores are higher", 13, "middle")
    for i in (0, 10, 20, 30, 40, 50, 60):
        s.text(px(i), y1 + 18, str(i), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "new scores", 13, "middle", SOFT)
    s.text(8, 326, "The change comes after item 30.", 13, fill=SOFT)
    return s


def few_tests() -> Svg:
    """What the two tests of the guide show about the error at every flow."""
    s = Svg(338, "What two tests and a greatest slope show about the error at every flow")
    tests, slope, claim = ((4, 0.38), (10, 0.10)), 0.25, 1.2
    x0, x1, y0, y1 = 52, 424, 40, 256
    px = lambda q: x0 + (x1 - x0) * (q - 2) / 8        # noqa: E731
    py = lambda v: y0 + (y1 - y0) * (1.5 - v) / 3      # noqa: E731
    flows = [2 + i / 40 for i in range(321)]
    high = [min(e + 0.2 + slope * abs(q - t) for t, e in tests) for q in flows]
    low = [max(e - 0.2 - slope * abs(q - t) for t, e in tests) for q in flows]
    s.text(8, 18, "Error of the model (kPa)", 14, bold=True)
    for v in (-1, 0, 1):
        s.line(x0, py(v), x1, py(v), GRID, 1)
        s.text(x0 - 8, py(v) + 5, num(v, 0), 13, "end", SOFT)
    s.path([(px(q), py(v)) for q, v in zip(flows, high)]
           + [(px(q), py(v)) for q, v in reversed(list(zip(flows, low)))], BLUE, 2, PALE,
           close=True)
    for v in (claim, -claim):
        s.line(x0, py(v), x1, py(v), ORANGE, 2, "6 4")
    s.text(x0 + 4, py(claim) - 7, "claim: at most 1.2", 13)
    s.text(px(7.2), py(0.12), "possible errors", 13, "middle")
    for (t, e), name, side in zip(tests, ("test 1", "test 2"), ("start", "end")):
        s.line(px(t), py(e - 0.2), px(t), py(e + 0.2), INK, 2.5)
        s.dot(px(t), py(e), 5, INK)
        s.text(px(t) + (8 if side == "start" else -10), py(e) + 5, name, 13, side, bold=True)
    for q in (2, 4, 6, 8, 10):
        s.text(px(q), y1 + 18, str(q), 13, "middle", SOFT)
    s.text((x0 + x1) / 2, y1 + 37, "flow (L/s)", 13, "middle", SOFT)
    s.text(8, 318, "Far from a test, more errors are possible.", 13, fill=SOFT)
    return s


FIGURES = {"pipeline": pipeline, "claims": layers_of_claims, "pump-map": pump_map,
           "toy-net": toy_net, "triangle": triangle, "toy-bounds": toy_bounds, "tree": tree,
           "splits": splits, "budget": budget, "slopes": slopes, "error-rate": error_rate,
           "conformal": conformal, "loop": loop, "chooser": lambda: chooser(0, 7),
           "chooser-2": lambda: chooser(7, 17),
           "test-or-proof": test_or_proof, "neuron": neuron, "toy-point": toy_point,
           "verdicts": verdicts, "cells": cells, "relu-lines": relu_lines, "backward": backward,
           "residual": residual, "tanh-lines": tanh_lines, "rounding": rounding,
           "quantise": quantise, "answer-sets": answer_sets, "noise": noise, "chain": chain,
           "cnn": cnn, "chord": chord, "family": family, "coverage": coverage,
           "effort": effort, "workflow": workflow, "next-steps": next_steps, "trees": trees,
           "wealth": wealth, "few-tests": few_tests}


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

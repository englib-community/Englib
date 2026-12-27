"""What the figures of the guides share: a small SVG writer, its colours, and the command line.

The figures are narrow (440 units) to be read on a phone, and are told apart by labels, dashes and
hatching as well as colour, for a grey-scale reader.
"""

from __future__ import annotations

import sys
from html import escape
from pathlib import Path

W = 440
INK, SOFT, GRID, BLUE, ORANGE = "#191919", "#555555", "#d9d9d9", "#1f5fa8", "#d9702b"
PALE, WARM = "#e8f0f9", "#fbeade"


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


def write(figures: dict, here: Path) -> int:
    """Write each figure as an SVG file in ``here``; with ``--check``, say which are out of date."""
    stale = []
    for name, draw in figures.items():
        path, svg = here / f"{name}.svg", draw().out()
        if "--check" in sys.argv:
            if not path.exists() or path.read_text(encoding="utf-8") != svg:
                stale.append(path.name)
        else:
            path.write_text(svg, encoding="utf-8")
    print("figures: " + ("out of date: " + ", ".join(stale) if stale else f"{len(figures)} OK"))
    return 1 if stale else 0

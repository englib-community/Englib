#!/usr/bin/env python3
"""Prove that a 3D printing program stays in the printer's volume and within its limits.

**A box, by hand.** A printer has a build volume of 220 × 220 × 250 mm, a firmware that stops at
12,000 mm/min, a hot end that melts 15 mm³/s at most (a filament of 1.75 mm: a section of
2.405 mm²), and does not extrude under 180 °C. The program prints a box of 20 × 20 mm, five layers
of 0.2 mm, with a line of 0.45 mm, at 1,500 mm/min (25 mm/s):

* the flow is 25 · 0.45 · 0.2 = 2.25 mm³/s, far under the limit;
* the filament per millimetre of line is 0.45 · 0.2 / 2.405 = 0.0374 mm, so a side of 20 mm
  needs 0.748 mm of filament;
* the first push of 0.8 mm of filament goes slowly (5 mm/s of filament, 12 mm³/s of plastic: it
  pushes plastic like a line does); the later ones only put back what a retraction pulled;
* the program waits for 200 °C (``M109``) before the first line that extrudes.

The checker proves this for every move. It refuses the same program when it goes faster than the
printer, extrudes before the wait for the temperature, pushes more plastic than the hot end can
melt, asks too much heat, or leaves the build volume: each with its line.

**Two towers.** With the bead (0.45 mm by 0.2 mm) and the head (a nozzle of 4 mm radius, and a
heater block and fan duct that reach 20 mm from the axis, 5 to 50 mm above the tip), the checker
also draws the plastic that each move leaves, and proves that the head never touches what an
earlier move printed, nor goes sideways closer than 0.2 mm above it. Two towers of 12 mm, 70 mm
apart, are fine; 5 mm apart, the block of the head would hit the first tower while the second is
printed, and the checker says on which line.

Usage:
    python3 print_program.py            # build, check, print a summary
    python3 print_program.py --write    # also refresh examples/certificates/

Question: Does a printing program stay within the printer and its limits?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, print_program_certificate

#: Millimetres of filament for one millimetre of a line of this width and height (d = 1.75 mm).
PER_MM = 0.45 * 0.2 / (math.pi * 1.75 ** 2 / 4)


def layers(count: int, x0: float, side: float = 20.0, y0: float = 100.0, feed: int = 1500,
           factor: float = 1.0, z_start: float = 0.0) -> list:
    """The lines of a square tower: one square for each layer, with a retraction between layers."""
    lines = []
    for k in range(1, count + 1):
        z = round(z_start + 0.2 * k, 3)
        corners = [(x0, y0), (x0 + side, y0), (x0 + side, y0 + side), (x0, y0 + side), (x0, y0)]
        lines.append(f"G1 Z{z} F600")
        lines.append(f"G1 X{corners[0][0]} Y{corners[0][1]} F7200")
        lines.append("G1 E0.8 F300")
        for (xa, ya), (xb, yb) in zip(corners, corners[1:]):
            e = round(math.hypot(xb - xa, yb - ya) * PER_MM * factor, 5)
            lines.append(f"G1 X{xb} Y{yb} E{e} F{feed}")
        lines.append("G1 E-0.8 F2400")
    return lines


HEADER = ["G21", "G90", "M83", "M140 S60", "M104 S200", "M190 S60", "M109 S200", "G28", "G92 E0"]
FOOTER = ["M104 S0", "M140 S0", "M30"]


def box(layers_count: int = 5, feed: int = 1500, factor: float = 1.0, heat: str = "M109 S200",
        side: float = 20.0, x0: float = 100.0) -> str:
    """The program of the box: a start, then a square for each layer, with a retraction between."""
    header = [heat if line == "M109 S200" else line for line in HEADER]
    lines = header + layers(layers_count, x0, side, feed=feed, factor=factor) + FOOTER
    return "\n".join(lines) + "\n"


def leaning_tower(shift: float) -> str:
    """A tower of 30 layers whose every layer is shifted sideways by `shift` mm from the one
    below: with a shift of 0.1 mm it leans a little; with 3 mm each layer hangs in the air."""
    lines = []
    for k in range(30):
        lines += layers(1, 100.0 + shift * k, side=10.0, z_start=0.2 * k)
    return "\n".join(HEADER + lines + FOOTER) + "\n"


def two_towers(second_x: float) -> str:
    """Two towers of 60 layers (12 mm), printed one after the other: the nozzle goes up 5 mm after
    the first, moves across, comes down at the start of the second."""
    first = layers(60, 60.0, side=10.0)
    top = round(0.2 * 60 + 5, 3)
    hop = [f"G1 Z{top} F600", f"G1 X{second_x} Y100.0 F7200"]
    second = layers(60, second_x, side=10.0)
    return "\n".join(HEADER + first + hop + second + FOOTER) + "\n"


#: The head of the printer: the nozzle (4 mm round), then the heater block and the fan duct, which
#: stand 5 to 50 mm above the tip and reach 20 mm from the axis.
HEAD = [(4, 0, 5), (20, 5, 50)]


def certificate(program: str, with_head: bool = False, rest: bool = False) -> dict:
    """The printer of the description, with the program. With `rest`, every line must rest on the
    bed or lie within 0.3 mm (across) of a line that tops out within 0.05 mm of its bottom. With
    the head, the head is checked
    against what is printed: a bead of 0.46 mm by 0.2 mm (it holds the lines of 0.45 mm by 0.2 mm
    that the program prints, with the 0.3 % that the rounding of π takes), and a lift of 0.2 mm for
    a move that goes sideways without extruding."""
    extra = dict(bead=(0.46, 0.2), head=HEAD, travel_lift=0.2) if with_head else {}
    if rest:
        extra["rest"] = (0, 0.05, 0.3)
    return print_program_certificate(
        program, start=(0, 0, 10), home=(0, 0, 0), volume=((0, 0, 0), (220, 220, 250)),
        max_feed=12000, filament_diameter=1.75, max_flow=15, max_hotend=260, max_bed=110,
        min_extrusion_temp=180, max_retraction=5, **extra)


def main() -> int:
    good = {"": certificate(box()), "towers": certificate(two_towers(140.0), True, True),
            "leaning": certificate(leaning_tower(0.1), True, True)}
    bad = {
        "too_fast": certificate(box(feed=15000)),
        "cold": certificate(box(heat="M104 S200")),
        "too_much_plastic": certificate(box(feed=6000, factor=9.0)),
        "leaves_volume": certificate(box(x0=210.0)),
        "too_hot": certificate(box().replace("M104 S200", "M104 S300")),
        "head_hits_tower": certificate(two_towers(75.0), True),
        "overhang": certificate(leaning_tower(3.0), True, True),
        "floating": certificate(box().replace("G1 Z0.2 F600", "G1 Z2.0 F600", 1), True, True),
        "arc": certificate(box().replace("G1 X120.0 Y100.0 E", "G2 X120.0 Y100.0 I10 J0 E")),
    }
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    for name, res in zip(["box", "towers", "leaning"] + list(bad), results):
        print(f"{name:18s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in ("box", "towers", "leaning"))
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        (out / "valid_print_program.json").write_text(json.dumps(good[""], indent=1) + "\n")
        for name in ("towers", "leaning"):
            (out / f"valid_print_program_{name}.json").write_text(
                json.dumps(good[name], indent=1) + "\n")
        for name, cert in bad.items():
            path = out / f"invalid_print_program_{name}.json"
            path.write_text(json.dumps(cert, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

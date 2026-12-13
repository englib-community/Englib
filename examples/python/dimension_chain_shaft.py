#!/usr/bin/env python3
"""Is this shaft drawing dimensioned right? Checks on the dimensions exported from a drawing.

A stepped shaft, along its axis (mm). Features, from left to right: the left end (the datum),
the bearing shoulder, the gear shoulder, the circlip groove and the right end. A bearing and a
gear sit side by side between the bearing shoulder and the circlip groove: that distance must
stay between 74.9 and 75.2 mm, or the parts do not fit (too short) or rattle (too long).

The good drawing places every feature once:
* left end to bearing shoulder 30 ± 0.1;
* bearing shoulder to gear shoulder 50 ± 0.1;
* bearing shoulder to circlip groove 75 ± 0.05 (the distance that matters, given directly);
* circlip groove to right end 15 ± 0.1;
* the overall length 120, as a reference dimension (no tolerance).

Proved: every feature placed exactly once, the overall length adds up, and the fit holds in the
worst case (74.95 to 75.05).

Refused, each with the reason an engineer would give:
* the overall length toleranced as well (120 ± 0.2): a redundant dimension;
* the right end not dimensioned: a missing dimension;
* the groove placed from the gear shoulder (25 ± 0.1) instead: the tolerances stack up to
  74.8 to 75.2, so a part within all its tolerances can fail the fit;
* the overall reference written as 125: it does not add up.

Then a floor plan along one wall (mm): wall, room, wall, room, wall, with the overall length as a
reference. A plan whose overall length does not add up is refused.

If the optional package ezdxf is installed, the good shaft drawing is also written as a DXF
file and read back, to show the extraction step. This says nothing about a real shaft: only that
the drawing data hold together.

Usage:
    python3 dimension_chain_shaft.py            # build, check, print a summary
    python3 dimension_chain_shaft.py --write    # also refresh examples/certificates/

Topic: Surveying and drawings
"""

from __future__ import annotations

import json
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, dimension_chain_certificate, dimension_chain_from_dxf

FEATURES = ["left end", "bearing shoulder", "gear shoulder", "circlip groove", "right end"]
T = "0.1"         # mm, the usual tolerance on this drawing
FIT = ("fit", "bearing shoulder", "circlip groove", "74.9", "75.2")
GOOD_DIMS = [("d1", "left end", "bearing shoulder", 30, "-" + T, T),
             ("d2", "bearing shoulder", "gear shoulder", 50, "-" + T, T),
             ("d3", "bearing shoulder", "circlip groove", 75, "-0.05", "0.05"),
             ("d4", "circlip groove", "right end", 15, "-" + T, T)]
OVERALL = ("L", "left end", "right end", 120)


def shaft(dims, refs=(OVERALL,)):
    """The shaft certificate with these dimensions and reference dimensions."""
    return dimension_chain_certificate(features=FEATURES, dimensions=dims, references=refs,
                                       requirements=[FIT], direction="along the axis")


GOOD = {"dimension_chain_shaft": shaft(GOOD_DIMS)}
BAD = {
    "dimension_chain_shaft_redundant": shaft(GOOD_DIMS + [OVERALL + ("-0.2", "0.2")], refs=()),
    "dimension_chain_shaft_missing": shaft(GOOD_DIMS[:3], refs=()),
    "dimension_chain_shaft_stack": shaft(
        GOOD_DIMS[:2] + [("d3", "gear shoulder", "circlip groove", 25, "-" + T, T)]
        + GOOD_DIMS[3:]),
    "dimension_chain_shaft_reference": shaft(GOOD_DIMS, refs=[OVERALL[:3] + (125,)]),
}
# A floor plan along one wall: wall 300, room 4200, wall 200, room 3600, wall 300; 8600 overall.
PLAN = ["outside west", "room 1 west", "room 1 east", "room 2 west", "room 2 east",
        "outside east"]
_steps = [300, 4200, 200, 3600, 300]
_plan_dims = [(f"p{i + 1}", PLAN[i], PLAN[i + 1], v, -10, 10) for i, v in enumerate(_steps)]


def plan(total):
    """The plan certificate, with the overall length shown as ``total``."""
    return dimension_chain_certificate(features=PLAN, dimensions=_plan_dims,
                                       references=[("overall", PLAN[0], PLAN[-1], total)],
                                       direction="along the north wall")


GOOD["dimension_chain_plan"] = plan(8600)
BAD["dimension_chain_plan_overall"] = plan(8800)


def dxf_round_trip():
    """Write the good shaft as a DXF drawing and read its dimensions back (needs ezdxf)."""
    try:
        import ezdxf
    except ImportError:
        return None
    x = {"left end": 0, "bearing shoulder": 30, "gear shoulder": 80, "circlip groove": 105,
         "right end": 120}
    doc = ezdxf.new(setup=True)
    msp = doc.modelspace()
    for i, (_, a, b, _v, lo, hi) in enumerate(GOOD_DIMS):
        d = msp.add_linear_dim(base=(0, -10 - 5 * i), p1=(x[a], 0), p2=(x[b], 0),
                               dimstyle="EZDXF")
        d.set_tolerance(float(hi), -float(lo))
        d.render()
    d = msp.add_linear_dim(base=(0, -40), p1=(0, 0), p2=(120, 0), text="(<>)", dimstyle="EZDXF")
    d.render()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "shaft.dxf"
        doc.saveas(path)
        names = {F(v): k for k, v in x.items()}
        return dimension_chain_from_dxf(path, axis="x", names=names, requirements=[FIT])


def main() -> int:
    certs = dict(GOOD)
    trip = dxf_round_trip()
    if trip is not None:
        certs["dimension_chain_shaft_from_dxf"] = trip
    results = check(list(certs.values()) + list(BAD.values()))
    names = list(certs) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if trip is None:
        print("(ezdxf is not installed: the DXF round trip was skipped)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", GOOD), ("invalid", BAD)):
            for name, c in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

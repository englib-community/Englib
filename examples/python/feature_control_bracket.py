#!/usr/bin/env python3
"""Do the GD&T frames on this drawing follow the datum rules?

A machined bracket. Datum A is the bottom face, B a side face, C the bore. The frames:
flatness of the bottom face; the side face perpendicular to A; four holes positioned from A,
B and C; the outer diameter in circular run-out to C; the curved top in surface profile to A
and B.

The rule set says which symbols take a datum and how many datums a frame may list. It comes
from ISO 1101:2017 (Table 2 and 8.2), cited by clause, and is marked as not reviewed by an
expert. Englib proves only that every frame obeys the rule set it is given.

Proved: every frame uses a symbol of the rule set, a tolerance above zero, datums that the
drawing defines, none twice, and a datum exactly when the symbol's rule asks for one.

Refused, each with the reason a checker of drawings would give:
* flatness with a datum (form tolerances take none);
* a hole position with no datum;
* a frame that refers to datum D, which the drawing does not define;
* datum A listed twice in one frame;
* "circularity", a name the rule set does not use (ISO 1101 says "roundness");
* four datums in one frame (ISO 1101 allows at most three);
* a tolerance of zero.

The drawing is made up for the example.

Usage:
    python3 feature_control_bracket.py            # build, check, print a summary
    python3 feature_control_bracket.py --write    # also refresh examples/certificates/

Topic: Surveying and drawings
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, feature_control_certificate

FRAMES = [("F1", "bottom face", "flatness", "0.05", []),
          ("F2", "side face", "perpendicularity", "0.1", ["A"]),
          ("F3", "4 holes Ø8", "position", "0.2", ["A", "B", "C"]),
          ("F4", "outer diameter", "circular run-out", "0.05", ["C"]),
          ("F5", "curved top", "surface profile", "0.3", ["A", "B"])]


def bracket(frames=FRAMES, datums=("A", "B", "C")):
    """The certificate for these frames."""
    return feature_control_certificate(datums=list(datums), frames=frames,
                                       source="bracket drawing (made up)")


def swap(fid, new):
    """The frames with ``fid`` replaced by ``new``."""
    return [new if f[0] == fid else f for f in FRAMES]


GOOD = {"feature_control_bracket": bracket()}
BAD = {
    "feature_control_bracket_flatness_datum": bracket(
        swap("F1", ("F1", "bottom face", "flatness", "0.05", ["A"]))),
    "feature_control_bracket_position_no_datum": bracket(
        swap("F3", ("F3", "4 holes Ø8", "position", "0.2", []))),
    "feature_control_bracket_undefined_datum": bracket(
        swap("F2", ("F2", "side face", "perpendicularity", "0.1", ["D"]))),
    "feature_control_bracket_datum_twice": bracket(
        swap("F5", ("F5", "curved top", "surface profile", "0.3", ["A", "A"]))),
    "feature_control_bracket_unknown_symbol": bracket(
        swap("F4", ("F4", "outer diameter", "circularity", "0.05", []))),
    "feature_control_bracket_four_datums": bracket(
        swap("F3", ("F3", "4 holes Ø8", "position", "0.2", ["A", "B", "C", "D"])),
        datums=["A", "B", "C", "D"]),
    "feature_control_bracket_zero_tolerance": bracket(
        swap("F2", ("F2", "side face", "perpendicularity", 0, ["A"]))),
}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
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

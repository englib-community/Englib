#!/usr/bin/env python3
"""Which configurations of a product to test, when there are too many to test them all.

A controller for machines is sold with seven options, 648 configurations on paper. Some are not
made: the cheap board C has no radio, the small power supply cannot feed the large display, and an
update over the air needs a radio. All data are INVENTED.

1. **Every pair of options** (strength 2): a short plan has every pair of levels that can be sold.
   Nobody wrote that board C cannot be updated over the air; it follows, and the certificate proves
   it instead of leaving the pair out in silence.
2. **Every three options** (strength 3): more tests, for failures that need three options together.
   The invented controller has one of each sort: a pair of options that hangs, and a set of three.

Usage:
    python3 covering_configurations.py            # plan, check, print a summary
    python3 covering_configurations.py --write    # also refresh examples/certificates/

Question: Which few configurations of a product or program show every failure of two or three
options? Topic: Reliability, risk and quality """

from __future__ import annotations

import copy
import itertools
import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, CoveringGap, check, covering_certificate, covering_plan)

OPTIONS = {
    "board": ["A", "B", "C"],
    "radio": ["none", "4G", "5G"],
    "display": ["none", "small", "large"],
    "supply": ["24 V", "230 V"],
    "bus": ["Modbus", "CAN", "OPC UA"],
    "update": ["USB", "over the air"],
    "logging": ["off", "on"],
}
NOT_MADE = [
    {"board": "C", "radio": "4G"}, {"board": "C", "radio": "5G"},
    {"radio": "none", "update": "over the air"},
    {"supply": "24 V", "display": "large"},
]


def fails(c):
    """The invented controller: never shown to the search."""
    return (c["radio"] == "5G" and c["bus"] == "CAN") or \
        (c["display"] == "small" and c["bus"] == "OPC UA" and c["update"] == "over the air")


def found(tests):
    """The causes of failure that the tests show."""
    out = set()
    for t in tests:
        c = dict(zip(OPTIONS, t))
        if fails(c):
            out.add("5G with CAN" if c["radio"] == "5G" and c["bus"] == "CAN" else
                    "small display with OPC UA and updates over the air")
    return sorted(out)


ALL = math.prod(len(v) for v in OPTIONS.values())
MADE = sum(not any(all(c[k] == v for k, v in d.items()) for d in NOT_MADE)
           for c in (dict(zip(OPTIONS, x)) for x in itertools.product(*OPTIONS.values())))
PAIRS = covering_plan(OPTIONS, 2, NOT_MADE)
PAIRS_CERT = covering_certificate(OPTIONS, PAIRS, 2, NOT_MADE)
THREES = covering_plan(OPTIONS, 3, NOT_MADE, start=PAIRS)
THREES_CERT = covering_certificate(OPTIONS, THREES, 3, NOT_MADE)
#: The six configurations sold most: what they leave out.
USUAL = PAIRS[:6]
try:
    covering_certificate(OPTIONS, USUAL, 2, NOT_MADE)
    GAP = None
except CoveringGap as e:
    GAP = e


# --- certificates
# ----------------------------------------------------------------------------------

def edited(cert, change):
    c = copy.deepcopy(cert)
    change(c)
    return c


GOOD = {"covering_array_pairs": PAIRS_CERT, "covering_array_threes": THREES_CERT}
BAD = {
    # a test left out
    "covering_array_gap": edited(PAIRS_CERT, lambda c: (c["tests"].pop(3), c.pop("atLeast"))),
    # "this pair is impossible", which does not follow from what is forbidden
    "covering_array_impossible": edited(PAIRS_CERT, lambda c: c["impossible"].append(
        {"combination": {"board": "A", "radio": "5G"}, "because": "update"})),
    # the impossible pair not mentioned
    "covering_array_silent": edited(PAIRS_CERT, lambda c: c.pop("impossible")),
    # a test of a configuration that is not made
    "covering_array_forbidden": edited(PAIRS_CERT, lambda c: c["tests"].append(
        ["C", "4G", "none", "24 V", "CAN", "USB", "off"])),
}


def main() -> int:
    print(f"{ALL} configurations on paper, {MADE} are made")
    print(f"pairs: {len(PAIRS)} tests (no plan has fewer than {PAIRS_CERT['atLeast']['tests']}); "
          f"failures found: {found(PAIRS) or 'none'}")
    for s in PAIRS_CERT.get("impossible", []):
        print(f"  impossible, shown by {s['because']}: {s['combination']}")
    print(f"threes: {len(THREES)} tests (no plan has fewer than "
          f"{THREES_CERT['atLeast']['tests']}); "
          f"failures found: {found(THREES)}")
    print(f"the first six tests alone: {GAP}\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for n, res in zip(names, results):
        print(f"{n:45s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != n.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for n, c in certs.items():
                (out / f"{prefix}_{n}.json").write_text(
                    json.dumps(c, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

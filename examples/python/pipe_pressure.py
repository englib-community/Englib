#!/usr/bin/env python3
"""Certify the pressure at the nodes of water distribution networks.

The pressure head at a node is its hydraulic head minus its elevation, ``H - z``: the height of
water that the pressure can hold up. A service needs a least value at every tap, and the pipes a
largest one. The certificate holds approximate flows and heads; Lean proves that the network has
exactly one exact steady state, that its heads differ from these by at most (junctions x tolerance),
and that the limits hold in the exact state.

* ``hill``, by hand. A tank with its water at 60 m feeds node 1, and node 1 feeds node 2 (heads in
  m, flows in m3/s, loss ``r Q^2``). Each node takes 0.1 m3/s. The first pipe (r = 100) carries
  0.2 and loses 100 x 0.04 = 4 m; the second (r = 200) carries 0.1 and loses 200 x 0.01 = 2 m. So
  the heads are 56 m and 54 m. With the ground at 20 m and 30 m, the pressure heads are 36 m and
  24 m: both above 20 m. With node 2 on a hill of 40 m, only 14 m are left: 6 m are missing.
* ``town``: two loops with the Hazen-Williams law, at least 20 m of pressure where water is taken
  and at most 45 m anywhere but at the tank (illustrative values).

Usage:
    python3 pipe_pressure.py            # build, check, print a summary
    python3 pipe_pressure.py --write    # also refresh examples/certificates/

Question: Is there enough pressure at every point of a water network?
Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import copy
import json
import sys
from dataclasses import replace
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, PipeNetwork, check, pipe_network_certificate

HILL = PipeNetwork(3, [(0, 1, F(100)), (1, 2, F(200))], {0: F(60)}, [F(0), F(1, 10), F(1, 10)],
                   elevations=[F(60), F(20), F(30)], min_pressure_head=F(20))

TOWN = PipeNetwork(
    7,
    [(0, 1, F(1500)), (1, 2, F(13000)), (2, 3, F(13000)), (1, 4, F(13000)),
     (4, 3, F(13000)), (4, 5, F(26000)), (3, 6, F(26000)), (5, 6, F(26000))],
    {0: F(60)}, [F(x, 1000) for x in (0, 0, 10, 10, 10, 8, 7)], law="hazen-williams",
    elevations=[F(60), F(15), F(18), F(21), F(20), F(17), F(16)],
    min_pressure_head=[None, None, F(20), F(20), F(20), F(20), F(20)],
    max_pressure_head=F(45))


def wrong(good: dict[str, dict]) -> dict[str, dict]:
    """Certificates that the checker must refuse."""
    bad = {"missing": pipe_network_certificate(replace(HILL, elevations=[F(60), F(20), F(40)]))}
    c = copy.deepcopy(good["town"])
    c["tolerance"] = 5  # 6 junctions x 5 m: too coarse to say anything about the pressure
    bad["coarse"] = c
    c = copy.deepcopy(good["hill"])
    # two more nodes, joined by a pipe without flow but to no reservoir
    c["pipes"].append({"u": 3, "v": 4, "resistance": 100})
    for name, value in (("demands", 0), ("heads", 50), ("elevations", 10)):
        c[name] += [value, value]
    c["flows"].append(0)
    bad["not_linked"] = c
    c = copy.deepcopy(good["hill"])
    del c["elevations"]
    bad["no_elevations"] = c
    return bad


def main() -> int:
    good = {"hill": pipe_network_certificate(HILL), "town": pipe_network_certificate(TOWN)}
    bad = wrong(good)
    results = check([*good.values(), *bad.values()])
    as_expected = True
    for name, r in zip([*good, *bad], results):
        if r.ok:
            text = (f"{r.verdict}: node {r.raw['closestNode']} is the closest to its limit, "
                    f"{float(F(r.raw['room'])):.2f} m away")
        else:
            text = f"refused: {r.error}"
        print(f"{name:14s}", text)
        as_expected &= r.ok == (name in good)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_pipes_pressure_{name}.json").write_text(
                    json.dumps(c, indent=1) + "\n")
        print(f"wrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("all results as expected" if as_expected else "UNEXPECTED RESULT")
    return 0 if as_expected else 1


if __name__ == "__main__":
    sys.exit(main())

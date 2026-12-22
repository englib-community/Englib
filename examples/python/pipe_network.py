#!/usr/bin/env python3
"""Certify steady states of water distribution networks.

``pipe_network_certificate`` (untrusted Python) solves the network in floating
point (Newton's method), then makes continuity hold **exactly** with rational
flows and keeps the energy equation ``H_u − H_v = r Q |Q|`` within an explicit
tolerance. Lean checks the state and proves, for the certified state:

* mass balance: the reservoirs supply exactly the total demand;
* power balance (Tellegen): Σ Q (H_u − H_v) = Σ H (supply − demand);
* certified flow directions wherever r Q² exceeds the tolerance.

Networks (heads in m, flows in m³/s, resistances in s²/m⁵, Darcy–Weisbach
``r = 8 f L / (g π² D⁵)`` rounded to integers):
* a branched network fed by one reservoir: exact, tolerance 0;
* a looped network with two loops;
* a looped network fed by two reservoirs;
* the two-loop layout with the Hazen–Williams law (``r Q |Q|^0.852``, flow exponent 1.852 from
  the US EPA Draft EPANET 2.2 Users Manual, Table 3.1); its resistances are illustrative.

Usage:
    python3 pipe_network.py            # build, check, print a summary
    python3 pipe_network.py --write    # also refresh examples/certificates/

Question: Do the flows and heads of a water network balance?
Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import fraction_text, read_fraction, ENGLIB_HOME, PipeNetwork, check, pipe_network_certificate


def branched() -> PipeNetwork:
    """Reservoir 0 (50 m) feeding a tree of five junctions."""
    pipes = [(0, 1, F(800)), (1, 2, F(2600)), (1, 3, F(2600)), (3, 4, F(5200)), (3, 5, F(5200))]
    demands = [F(0), F(5, 1000), F(10, 1000), F(5, 1000), F(8, 1000), F(7, 1000)]
    return PipeNetwork(6, pipes, {0: F(50)}, demands)


def two_loops() -> PipeNetwork:
    """Reservoir 0 (60 m) and six junctions forming two loops."""
    pipes = [(0, 1, F(400)), (1, 2, F(2600)), (2, 3, F(2600)), (1, 4, F(2600)),
             (4, 3, F(2600)), (4, 5, F(5200)), (3, 6, F(5200)), (5, 6, F(5200))]
    demands = [F(0), F(5, 1000), F(10, 1000), F(10, 1000), F(10, 1000), F(8, 1000), F(7, 1000)]
    return PipeNetwork(7, pipes, {0: F(60)}, demands)


def two_reservoirs() -> PipeNetwork:
    """Reservoirs 0 (55 m) and 5 (52 m) feeding a looped network."""
    pipes = [(0, 1, F(800)), (1, 2, F(2600)), (2, 3, F(2600)), (3, 4, F(2600)),
             (1, 4, F(5200)), (5, 4, F(800)), (2, 4, F(5200))]
    demands = [F(0), F(6, 1000), F(9, 1000), F(12, 1000), F(8, 1000), F(0)]
    return PipeNetwork(6, pipes, {0: F(55), 5: F(52)}, demands)


def hazen_williams() -> PipeNetwork:
    """The two-loop layout with the Hazen–Williams law (illustrative resistances)."""
    pipes = [(0, 1, F(1500)), (1, 2, F(13000)), (2, 3, F(13000)), (1, 4, F(13000)),
             (4, 3, F(13000)), (4, 5, F(26000)), (3, 6, F(26000)), (5, 6, F(26000))]
    demands = [F(0), F(5, 1000), F(10, 1000), F(10, 1000), F(10, 1000), F(8, 1000), F(7, 1000)]
    return PipeNetwork(7, pipes, {0: F(60)}, demands, law="hazen-williams")


NETWORKS = {"branched": branched(), "two_loops": two_loops(), "two_reservoirs": two_reservoirs(),
            "hazen_williams": hazen_williams()}


def tampered(certs: dict[str, dict]) -> dict[str, dict]:
    """Wrong certificates the checker must reject."""
    bad = {}
    c = copy.deepcopy(certs["branched"])
    c["flows"][2] = fraction_text(read_fraction(c["flows"][2]) + F(1, read_fraction(c["flows"][2]).denominator))  # breaks continuity
    bad["continuity"] = c
    c = copy.deepcopy(certs["two_loops"])
    c["tolerance"] = 0  # claims an exact solution of a looped network
    bad["tolerance_too_small"] = c
    c = copy.deepcopy(certs["two_reservoirs"])
    c["reservoirs"][1]["head"] = 60  # another reservoir level
    bad["reservoir_head"] = c
    c = copy.deepcopy(certs["hazen_williams"])
    del c["law"]  # the same state checked with the quadratic law
    bad["wrong_law"] = c
    return bad


def main() -> int:
    certs = {name: pipe_network_certificate(net) for name, net in NETWORKS.items()}
    for name, c in certs.items():
        tol = read_fraction(c["tolerance"])
        print(f"{name:18s} {len(c['heads'])} nodes, {len(c['pipes'])} pipes, "
              f"energy tolerance {float(tol):.1e} m")
    bad = tampered(certs)
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(tampered) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        if res.ok:
            status = f"{res.verdict}, supply = demand = {float(F(res.supply)):.4f} m³/s"
        else:
            status = f"REJECTED: {res.error}"
        print(f"{name:34s} {status}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_pipes_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_pipes_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

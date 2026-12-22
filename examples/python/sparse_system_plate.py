#!/usr/bin/env python3
"""A heated plate: does its temperature stay below the limit everywhere?

A square metal plate is heated evenly (for example by electronics mounted on it), and its four
edges are held at the temperature of the frame. The plate is cut into a grid of small squares;
each square passes heat to its four neighbours. This gives one equation per square:
``K u = f``, where ``u`` is how much warmer each square is than the frame. Large models like
this one have thousands or millions of unknowns, but each equation has only five terms.

A floating-point solver gives an answer ``v``. Englib does not trust it. The certificate
(``sparse-system``) also holds a rounded Cholesky factor of ``K − μ I``. With it the checker
proves that ``K`` is at least ``μ`` stiff in every direction, then that the true temperatures
are within ``|K v − f| / μ`` of ``v``, and below the limit. The work grows with the size of the
factor, not with the square of the number of unknowns.

Proved here:
* a 30 × 30 grid (900 unknowns): the temperature rise stays below 60 K everywhere.

Refused:
* the same plate with a limit of 50 K (the centre reaches about 53 K);
* a certificate that claims ``K`` is 4 times stiffer than it is.

With ``--large N``, also builds an ``N × N`` grid and checks it with the native checker
``englib-check`` (``lake build englib-check``), which is much faster on large models.

Usage:
    python3 sparse_system_plate.py            # build, check, print a summary
    python3 sparse_system_plate.py --write    # also refresh examples/certificates/
    python3 sparse_system_plate.py --large 100

Question: Does the temperature of a heated plate stay below its limit everywhere?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)

from englib_cert import fraction_text, read_fraction, ENGLIB_HOME, check, solve_spd, sparse_system_certificate

SIDE = 30                         # squares along each side
CONDUCTANCE = 2                   # W/K between two neighbouring squares (and to the frame)
HEAT = Fraction(3, 2)             # W into each square
LIMIT = 60                        # K, the largest temperature rise allowed
TIGHT_LIMIT = 50                  # K, a limit the plate does not meet


def plate(side):
    """The entries of ``K`` (W/K) and the heat ``f`` (W) of a ``side × side`` plate."""
    entries = []
    for r in range(side):
        for c in range(side):
            i = r * side + c
            entries.append((i, i, 4 * CONDUCTANCE))   # four links, to neighbours or the frame
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                rr, cc = r + dr, c + dc
                if 0 <= rr < side and 0 <= cc < side:
                    entries.append((i, rr * side + cc, -CONDUCTANCE))
    return entries, [HEAT] * (side * side)


def certificate(side, limit):
    entries, f = plate(side)
    v = solve_spd(entries, f)
    return sparse_system_certificate(entries, f, v, limit=[limit] * len(f),
                                     source=f"{side} x {side} heated plate, limit {limit} K")


def large(side):
    fast = ENGLIB_HOME / ".lake" / "build" / "bin" / "englib-check"
    t = time.time()
    cert = certificate(side, LIMIT)
    print(f"{side} x {side} plate: certificate written in {time.time() - t:.1f} s")
    if not fast.exists():
        print("  (build the native checker with `lake build englib-check` to check it)")
        return True
    path = ENGLIB_HOME / ".lake" / f"plate_{side}.json"
    path.write_text(json.dumps(cert))
    t = time.time()
    proc = subprocess.run([str(fast), str(path)], capture_output=True, text=True)
    print(f"  englib-check: {proc.stdout.strip()[:300]} ({time.time() - t:.1f} s)")
    return proc.returncode == 0


def main() -> int:
    good = {"sparse_system_plate": certificate(SIDE, LIMIT)}
    too_hot = certificate(SIDE, TIGHT_LIMIT)
    too_stiff = json.loads(json.dumps(good["sparse_system_plate"]))
    too_stiff["mu"] = fraction_text(read_fraction(too_stiff["mu"]) * 4)
    bad = {"sparse_system_plate_too_hot": too_hot, "sparse_system_plate_too_stiff": too_stiff}
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:45s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:150]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--large" in sys.argv:
        ok_all &= large(int(sys.argv[sys.argv.index("--large") + 1]))
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", good), ("invalid", bad)):
            for name, c in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""How far can a neural network run in half precision be from the same network in exact
arithmetic? All data are invented.

A ReLU network 2-16-16-1 with random weights stored in binary16 (half precision). A property
proved of the network in exact arithmetic holds for the deployed network only up to the distance
between the two at the same input. The certificate bounds that distance for every input in
[-1, 1]², split 4 × 4: run in binary16, every product and sum rounded to nearest, the sums in
any order (so any kernel, with or without fused multiply-add), the output differs from the exact
output at the same input by at most the claimed gap.

Results:
* binary16: a gap of about 0.057, about 41 times the largest gap seen at random inputs (the
  bound holds for every rounding and every order of the sums); the looser gap of earlier
  versions of the checker, about 0.077 (56 times), is still accepted;
* the same network run in binary32 and binary64: gaps about 2^13 and 2^42 times smaller;
* refused: binary16 claimed with half the gap the checker computes.

Runs at random binary16 inputs stay within the proved gap: an exact simulation of binary16 with
sums from left to right, and, when numpy is available, numpy in float16 and float32 against the
binary16 and binary32 gaps (a test of the producer, not a proof: the proof is the certificate).

Usage:
    python3 relu_float_gap.py            # build, check, print a summary
    python3 relu_float_gap.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import struct
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, relu_eval
from englib_cert.neural_net_float_gap import relu_float_gap, relu_float_gap_certificate

SIZES = (2, 16, 16, 1)
BOX = ([-1, -1], [1, 1])
SPLITS = [4, 4]


def f16(x: float) -> float:
    """``x`` rounded to binary16 (to nearest, ties to even)."""
    return struct.unpack("<e", struct.pack("<e", x))[0]


def rnd16(x: Fraction) -> Fraction:
    """``x`` rounded exactly to nearest, ties to even, in binary16 (precision 11, least exponent
    -14; no overflow in this example)."""
    if x == 0:
        return x
    n, d = abs(x.numerator), x.denominator
    e = n.bit_length() - d.bit_length()
    if Fraction(n, d) < Fraction(2) ** e:
        e -= 1
    q = max(e - 10, -24)
    return round(x / Fraction(2) ** q) * Fraction(2) ** q


def network(seed=5):
    """Random weights, stored in binary16."""
    rng = random.Random(seed)
    return [([[f16(rng.gauss(0, 1 / m ** 0.5)) for _ in range(m)] for _ in range(n)],
             [f16(rng.uniform(-0.1, 0.1)) for _ in range(n)]) for m, n in zip(SIZES, SIZES[1:])]


NET = network()
GAPS = {fmt: relu_float_gap(NET, *BOX, SPLITS, fmt)[0]
        for fmt in ("binary16", "binary32", "binary64")}


def cert(fmt, gap=None, name=""):
    """The claim for the network run in ``fmt`` (by default the gap the checker computes)."""
    return relu_float_gap_certificate(layers=NET, input_low=BOX[0], input_high=BOX[1],
                                      splits=SPLITS, fmt=fmt, gap=gap,
                                      name=f"random 2-16-16-1 in binary16, {name}")


#: The gap of binary16 that the checker computed before it bounded the rounding of the sums by
#: the signs of their terms (``gaps`` instead of ``gapsT``): a claim made then stays valid.
EARLIER_GAP = Fraction(5695880944213020433, 73786976294838206464)

GOOD = {"relu_float_gap_binary16": cert("binary16", [EARLIER_GAP], name="run in binary16"),
        "relu_float_gap_binary16_tighter":
        cert("binary16", name="run in binary16, the tighter gap")}
BAD = {"relu_float_gap_binary16_tight":
       cert("binary16", [GAPS["binary16"] / 2], name="half the gap of binary16 claimed")}


def simulate(x):
    """The network run in binary16 at the input ``x``: products and sums rounded, from left to
    right."""
    v = [Fraction(a) for a in x]
    for i, (W, b) in enumerate(NET):
        out = []
        for row, bi in zip(W, b):
            s = Fraction(bi)
            for w, a in zip(row, v):
                s = rnd16(s + rnd16(Fraction(w) * a))
            out.append(s)
        v = [max(Fraction(0), a) for a in out] if i < len(NET) - 1 else out
    return v


def numpy_gaps(inputs):
    """The greatest distance of numpy in float16 and in float32 from the exact output at the
    inputs (``None`` if numpy is missing)."""
    try:
        import numpy as np
    except ImportError:
        return None
    out = {}
    for dt in (np.float16, np.float32):
        W = [(np.array(w, dtype=dt), np.array(b, dtype=dt)) for w, b in NET]
        worst = Fraction(0)
        for x in inputs:
            v = np.array(x, dtype=dt)
            for i, (w, b) in enumerate(W):
                v = w @ v + b
                if i < len(W) - 1:
                    v = np.maximum(v, dt(0))
            worst = max(worst, abs(Fraction(float(v[0])) - relu_eval(NET, x)[0]))
        out[np.dtype(dt).name] = worst
    return out


def main() -> int:
    for fmt, g in GAPS.items():
        print(f"proved gap, run in {fmt}: {float(g):.3e}")
    rng = random.Random(3)
    inputs = [[f16(rng.uniform(-1, 1)) for _ in range(2)] for _ in range(300)]
    worst = max(abs(simulate(x)[0] - relu_eval(NET, x)[0]) for x in inputs)
    print(f"binary16 simulated at {len(inputs)} random inputs: largest gap {float(worst):.3e}")
    print(f"proved / largest seen, binary16: {float(GAPS['binary16'] / worst):.1f} "
          f"(earlier versions of the checker: {float(EARLIER_GAP / worst):.1f})")
    ok_all = worst <= GAPS["binary16"] < EARLIER_GAP
    np_gaps = numpy_gaps(inputs)
    if np_gaps is not None:
        for name, fmt in (("float16", "binary16"), ("float32", "binary32")):
            print(f"numpy {name} at {len(inputs)} random inputs: largest gap "
                  f"{float(np_gaps[name]):.3e}")
            ok_all &= np_gaps[name] <= GAPS[fmt]
    print()
    out = ENGLIB_HOME / "examples" / "certificates"
    results = check(list(GOOD.values()) + list(BAD.values()), base=out)
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

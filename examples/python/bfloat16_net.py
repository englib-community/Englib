#!/usr/bin/env python3
"""A neural network run in bfloat16 with sums in binary32, as accelerators run it. All data are
invented.

A ReLU network 2-16-16-1 with random weights stored in bfloat16 (each one a binary32 number
rounded to nearest, ties to even, to its upper 16 bits). It runs as Google's Cloud TPU
documentation ("Improve your model's performance with bfloat16") describes matrix products:
bfloat16 inputs and weights, products exact, sums in binary32; each output of a layer is
rounded back to bfloat16 for the next layer, and subnormal results may be flushed to zero.
The product of two bfloat16 numbers has at most 16 significant bits, so it is a binary32 number
unless it is tiny (`Englib.Float.Binary.bfloat16_mul_isFloat_binary32`): exact products are
then what a binary32 multiply-accumulate unit computes, an assumption the checker states (a unit
that flushes binary32 subnormal results may flush a product below 2^-126 in magnitude).

Results:
* the bounds the checker computes for this run, over the inputs in [-1, 1]², split 4 × 4;
* refused: the same bounds claimed when the whole network runs in bfloat16 (sums too), whose
  rounding errors, with 8 bits of precision, are much larger.

A simulation of the mixed-precision run at random bfloat16 inputs (exact products, sums rounded
to binary32 in order, outputs rounded to bfloat16) stays within the proved bounds: a test of the
producer, not a proof.

Usage:
    python3 bfloat16_net.py            # build, check, print a summary
    python3 bfloat16_net.py --write    # also refresh examples/certificates/

Question: Do the outputs of a neural network run in bfloat16 stay within bounds for every input
in a range?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import struct
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, relu_float_bounds, relu_float_bounds_certificate

SIZES = (2, 16, 16, 1)
BOX = ([-1, -1], [1, 1])
SPLITS = [4, 4]
#: The run: products exact, sums in binary32, outputs rounded to bfloat16, subnormals flushed.
MIXED = {"fmt": "binary32", "products": "exact", "output": "bfloat16", "subnormals": "flush"}


def f32(x: float) -> float:
    """``x`` rounded to binary32 (to nearest, ties to even)."""
    return struct.unpack("<f", struct.pack("<f", x))[0]


def bf16(x: float) -> float:
    """``x`` rounded to binary32, then to bfloat16: its upper 16 bits, to nearest, ties to even
    (finite values only)."""
    b = struct.unpack("<I", struct.pack("<f", x))[0]
    b = ((b + 0x7FFF + ((b >> 16) & 1)) >> 16) << 16
    return struct.unpack("<f", struct.pack("<I", b & 0xFFFFFFFF))[0]


def rnd(x: Fraction, p: int, emin: int = -126) -> Fraction:
    """``x`` rounded exactly to nearest, ties to even, in the binary format of precision ``p``
    and least exponent ``emin`` (exponent range unbounded above): ``Binary.roundRaw``."""
    if x == 0:
        return x
    n, d = abs(x.numerator), x.denominator
    e = n.bit_length() - d.bit_length()
    if Fraction(n, d) < Fraction(2) ** e:
        e -= 1
    q = max(e - p + 1, emin - p + 1)
    return round(x / Fraction(2) ** q) * Fraction(2) ** q


def network(seed=11):
    """Random weights, stored in bfloat16."""
    rng = random.Random(seed)
    return [([[bf16(rng.gauss(0, 1 / m ** 0.5)) for _ in range(m)] for _ in range(n)],
             [bf16(rng.uniform(-0.1, 0.1)) for _ in range(n)]) for m, n in zip(SIZES, SIZES[1:])]


NET = network()


def cert(low=None, high=None, name="", **run):
    """The claim for the run ``run`` (by default the bounds the checker computes)."""
    return relu_float_bounds_certificate(layers=NET, input_low=BOX[0], input_high=BOX[1],
                                         splits=SPLITS, output_low=low, output_high=high,
                                         name=f"random 2-16-16-1 in bfloat16, {name}", **run)


MIXED_BOUNDS = relu_float_bounds(NET, *BOX, SPLITS, MIXED["fmt"], MIXED["products"],
                                 MIXED["output"], MIXED["subnormals"])
GOOD = {"relu_float_bounds_bfloat16_mixed":
        cert(name="products exact, sums binary32, outputs bfloat16, subnormals flushed",
             **MIXED)}
BAD = {"relu_float_bounds_bfloat16_sums_tight":
       cert(*MIXED_BOUNDS, name="sums in bfloat16, claimed with the bounds of binary32 sums",
            fmt="bfloat16")}


def simulate(x):
    """The mixed-precision run at the input ``x`` (bfloat16 numbers): products exact, sums
    rounded to binary32 from left to right, outputs rounded to bfloat16."""
    v = [Fraction(a) for a in x]
    for i, (W, b) in enumerate(NET):
        out = []
        for row, bi in zip(W, b):
            s = Fraction(bi)
            for w, a in zip(row, v):
                s = rnd(s + Fraction(w) * a, 24)
            out.append(rnd(s, 8))
        v = [max(Fraction(0), a) for a in out] if i < len(NET) - 1 else out
    return v


def main() -> int:
    lo, hi = MIXED_BOUNDS
    print(f"products exact, sums binary32, outputs bfloat16: {float(lo[0]):.6f} to "
          f"{float(hi[0]):.6f}")
    rng = random.Random(3)
    runs = [simulate([bf16(rng.uniform(-1, 1)) for _ in range(2)])[0] for _ in range(500)]
    print(f"simulated at 500 random inputs: {float(min(runs)):.6f} to {float(max(runs)):.6f}")
    ok_all = lo[0] <= min(runs) and max(runs) <= hi[0]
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

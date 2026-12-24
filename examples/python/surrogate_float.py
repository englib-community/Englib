#!/usr/bin/env python3
"""Bounds on the outputs of a neural network as it runs in floating point. All data are invented.

A ReLU network 2-32-32-1 with random weights stored in binary32 (as a training run in float32
leaves them). The certificates bound its output for every input in [-1, 1]², split 4 × 4, when
it runs in floating point: every product and sum rounded to nearest, the sums in any order (so
any BLAS kernel, with or without fused multiply-add).

Results:
* binary32: the bounds are those of exact arithmetic widened by about 2e-5;
* binary16 (half precision): widened by about 0.15, a margin a claim must leave;
* refused: the exact bounds claimed for binary16, and inputs up to 40000 in binary16, where a
  sum may exceed the largest number of the format (65504);
* mixed precision as tensor cores run it: products exact, sums in binary32, every output of a
  layer rounded to binary16: widened by about 0.0075 (the roundings to binary16 dominate);
  outputs stored in the 8-bit format E4M3 of the OCP 8-bit Floating Point Specification: widened
  by about 1.1;
* refused: the tensor-core run claimed with the bounds of binary32, and sums in E4M3 (rows of 32
  terms are too long for its precision);
* the binary32 claim again with its weights in NumPy files beside the certificate (float32, as
  training leaves them), bound by their SHA-256; refused when a file differs from its hash.

Runs of numpy in float32 and float16 at random inputs stay within the proved bounds (a test of
the producer, not a proof: the proof is the certificate).

Usage:
    python3 surrogate_float.py            # build, check, print a summary
    python3 surrogate_float.py --write    # also refresh examples/certificates/

Question: Do the outputs of a neural network stay within bounds for every input in a range?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import struct
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, array_file, check, relu_bounds, relu_float_bounds,
                         relu_float_bounds_certificate)

SIZES = (2, 32, 32, 1)
BOX = ([-1, -1], [1, 1])
SPLITS = [4, 4]


def f32(x: float) -> float:
    """``x`` rounded to binary32."""
    return struct.unpack("f", struct.pack("f", x))[0]


def network(seed=7):
    """Random weights, stored in binary32."""
    rng = random.Random(seed)
    return [([[f32(rng.gauss(0, 1 / m ** 0.5)) for _ in range(m)] for _ in range(n)],
             [f32(rng.uniform(-0.1, 0.1)) for _ in range(n)]) for m, n in zip(SIZES, SIZES[1:])]


NET = network()


def cert(fmt, low=None, high=None, box=BOX, products=None, output=None):
    """The claim for the format ``fmt`` (by default the bounds the checker computes), mixed
    precision if ``products`` or ``output`` are given."""
    how = fmt if products is None and output is None else \
        f"products {products}, sums {fmt}, outputs {output}"
    return relu_float_bounds_certificate(layers=NET, input_low=box[0], input_high=box[1],
                                         splits=SPLITS, fmt=fmt, output_low=low,
                                         output_high=high, products=products, output=output,
                                         name=f"random 2-32-32-1, {how}")


EXACT = relu_bounds(NET, *BOX, SPLITS)
GOOD = {"relu_float_bounds_binary32": cert("binary32"),
        "relu_float_bounds_binary16": cert("binary16"),
        "relu_float_bounds_tensor_core": cert("binary32", products="exact", output="binary16"),
        "relu_float_bounds_e4m3_out": cert("binary32", products="exact", output="e4m3")}
B32 = relu_float_bounds(NET, *BOX, SPLITS, "binary32")
BAD = {"relu_float_bounds_binary16_exact": cert("binary16", *EXACT),
       "relu_float_bounds_binary16_overflow": cert("binary16", [-10 ** 6], [10 ** 6],
                                                   ([-40000, -40000], [40000, 40000])),
       "relu_float_bounds_tensor_core_tight": cert("binary32", *B32, products="exact",
                                                   output="binary16"),
       "relu_float_bounds_e4m3_sums": cert("e4m3", [-10], [10])}


ARRAYS = "arrays"  # the folder of the NumPy files, beside the certificates


def with_files(c, directory, stem, tamper=False):
    """``c`` with the weights and biases of each layer in float32 NumPy files written to
    ``directory/arrays`` (``tamper``: the hash of a file other than the one written)."""
    (directory / ARRAYS).mkdir(parents=True, exist_ok=True)
    out = dict(c)
    out["layers"] = []
    for i, (w, b) in enumerate(NET):
        ws = array_file(directory, f"{ARRAYS}/{stem}_w{i}.npy", w, "float32")
        bs = array_file(directory, f"{ARRAYS}/{stem}_b{i}.npy", b, "float32")
        out["layers"].append({"weights": ws, "bias": bs})
    if tamper:
        out["layers"][0]["weights"]["sha256"] = "0" * 64
    return out


def sample_runs(n=2000):
    """The output of numpy in float32 and float16 at random inputs of the box: least and greatest
    (``None`` if numpy is missing)."""
    try:
        import numpy as np
    except ImportError:
        return None
    rng = np.random.default_rng(1)
    out = {}
    for dt in (np.float32, np.float16):
        W = [(np.array(w, dtype=dt), np.array(b, dtype=dt)) for w, b in NET]
        x = rng.uniform(-1, 1, size=(n, 2)).astype(dt)
        for i, (w, b) in enumerate(W):
            x = x @ w.T + b
            if i < len(W) - 1:
                x = np.maximum(x, dt(0))
        out[np.dtype(dt).name] = (float(x.min()), float(x.max()))
    return out


def main() -> int:
    print(f"exact arithmetic: {float(EXACT[0][0]):.6f} to {float(EXACT[1][0]):.6f}")
    for fmt in ("binary32", "binary16"):
        lo, hi = relu_float_bounds(NET, *BOX, SPLITS, fmt)
        print(f"{fmt}:         {float(lo[0]):.6f} to {float(hi[0]):.6f}"
              f"  (widened by {float(EXACT[0][0] - lo[0]):.1e})")
    runs = sample_runs()
    if runs:
        for name, (a, b) in runs.items():
            print(f"numpy {name} at 2000 random inputs: {a:.6f} to {b:.6f}")
    print()
    out = ENGLIB_HOME / "examples" / "certificates"
    if "--write" in sys.argv:
        GOOD["relu_float_bounds_binary32_npy"] = with_files(GOOD["relu_float_bounds_binary32"],
                                                            out, "relu32")
        BAD["relu_float_bounds_npy_hash"] = with_files(GOOD["relu_float_bounds_binary32"], out,
                                                       "relu32", tamper=True)
        BAD["relu_float_bounds_npy_hash"]["name"] = "weights file differs from its hash"
    results = check(list(GOOD.values()) + list(BAD.values()), base=out)
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if runs:
        for (name, (a, b)), fmt in zip(runs.items(), ("binary32", "binary16")):
            lo, hi = relu_float_bounds(NET, *BOX, SPLITS, fmt)
            ok_all &= float(lo[0]) <= a and b <= float(hi[0])
    if "--write" in sys.argv:
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

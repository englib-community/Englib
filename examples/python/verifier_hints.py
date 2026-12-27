#!/usr/bin/env python3
"""A proof found by another verifier, checked: the splits of α,β-CROWN become a certificate.

The verifier α,β-CROWN was run on ``examples/models/stopping.onnx``, a network that estimates a
stopping distance from the speed and the wetness of a road, twice: with splits on the signs of its
ReLUs, and with splits on its two inputs. The property: the estimate stays below a limit, for every
speed and wetness between 0 and 1. ``data/abcrown_stopping.json`` holds the cases that it proved,
recorded with ``recorders/record_abcrown.py``. The verifier is not needed here, and not trusted: the
producer proves each case again, and the checker computes every bound exactly.

- the cases of the two runs become trees of splits, and these the proofs of two certificates;
- half of the cases alone: the producer finds the rest of the proof;
- a lower limit, which the network exceeds: no proof comes out, whatever the hints say, but the
  input that exceeds it.

Usage:
    python3 verifier_hints.py

Question: Can a proof found by a fast verifier be checked without trusting that verifier?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, OnnxVnnlibCounterexample, check,
                         onnx_vnnlib_proof_certificate, verifier_hints)

MODEL = ENGLIB_HOME / "examples" / "models" / "stopping.onnx"
RECORD = Path(__file__).resolve().parent / "data" / "abcrown_stopping.json"


def query(limit: str) -> str:
    """The inputs where the estimate reaches the limit."""
    lines = ["(declare-const X_0 Real)", "(declare-const X_1 Real)", "(declare-const Y_0 Real)"]
    lines += [f"(assert (>= X_{i} 0))\n(assert (<= X_{i} 1))" for i in range(2)]
    return "\n".join(lines + [f"(assert (>= Y_0 {limit}))"]) + "\n"


def main() -> int:
    record = json.loads(RECORD.read_text(encoding="utf-8"))
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        net, prop = folder / MODEL.name, folder / "limit.vnnlib"
        shutil.copyfile(MODEL, net)
        for kind in ("neurons", "inputs"):
            limit, leaves = record[kind]["limit"], record[kind]["leaves"]
            prop.write_text(query(limit))
            for some, what in ((leaves, "all"), (leaves[::2], "half")):
                cert = onnx_vnnlib_proof_certificate(net, prop, hints=verifier_hints(some, prop))
                result = check([cert], base=folder)[0]
                found = sum("backward" in s for s in cert["proofs"][0])
                print(f"splits on {kind:7s}  {what:4s} the {len(leaves):2d} cases  ->  "
                      f"{found:2d} leaves, below {limit}: "
                      f"{result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
                ok &= result.ok
        prop.write_text(query("2.3"))
        tree = verifier_hints([{**leaf, "claims": []} for leaf in record["neurons"]["leaves"]])
        try:
            onnx_vnnlib_proof_certificate(net, prop, hints=[tree])
            ok = False
        except OnnxVnnlibCounterexample as err:
            print(f"below 2.3 is false: {err}")
    print("\nall results as expected" if ok else "\nUNEXPECTED RESULT")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

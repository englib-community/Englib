#!/usr/bin/env python3
"""Networks in ONNX files and properties in VNN-LIB files: the checker reads both. All data are
invented.

The certificates name the files with their SHA-256 and hold a proof, so that no tool stands between
the files and the verdict.

- ``small_cnn.onnx``, a residual convolutional network with a batch normalisation and a max pooling:
  every image within 1/50 of a nominal one, in each pixel, keeps its class. A property of version 1
  of VNN-LIB, with one disjunct for each other class.
- ``stopping.onnx``, a network that estimates a stopping distance from the speed and the wetness of
  the road: a speed higher by at least 0.1 never gives an estimate shorter by more than 0.01. A
  property of version 2.0, on the same network used twice (``equal-to``).
- ``stopping_coarse.onnx``, the same network with rounded weights: its estimate is within 0.1 of the
  first one everywhere, and within 0.05. Version 2.0, on two networks (``isomorphic-to``). The
  proofs name the nodes of the two networks as ``twins``: the checker bounds their differences.
- false: the two estimates within 0.001. The producer finds an input that shows it.
- refused: the first proof for images within 1/5; a file that is not the one named; a network with
  an operator that is not supported, refused by its name; the second proof without its splits; and
  the last proof without its ``twins``.

Usage:
    python3 onnx_vnnlib_property.py            # build, check, print a summary
    python3 onnx_vnnlib_property.py --write    # also refresh examples/certificates/

Question: Can a property of the network in an ONNX file be proved without trusting any tool?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import shutil
import sys
import tempfile
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, OnnxNet, OnnxVnnlibCounterexample, check,
                         onnx_vnnlib_proof_certificate)

MODELS = ENGLIB_HOME / "examples" / "models"
OUT = ENGLIB_HOME / "examples" / "certificates"
#: The nominal image: a bright diagonal on a dark background.
IMAGE = [1 if r == c else 0 for r in range(6) for c in range(6)]


def robust(radius: str) -> str:
    """The images within ``radius`` of the nominal one that another class wins."""
    net = OnnxNet((MODELS / "small_cnn.onnx").read_bytes())
    scores = net.run(IMAGE)[-1]
    top = max(range(len(scores)), key=lambda k: scores[k])
    lines = [f"; images within {radius} of the nominal one that do not get the class {top}"]
    lines += [f"(declare-const X_{i} Real)" for i in range(len(IMAGE))]
    lines += [f"(declare-const Y_{k} Real)" for k in range(len(scores))]
    for i, a in enumerate(IMAGE):
        lines += [f"(assert (>= X_{i} {'(- 1 ' + radius + ')' if a else '0'}))",
                  f"(assert (<= X_{i} {1 if a else radius}))"]
    lines.append("(assert (or " + " ".join(f"(and (>= Y_{k} Y_{top}))" for k in range(len(scores))
                                           if k != top) + "))")
    return "\n".join(lines) + "\n"


FASTER = """; a higher speed with a shorter stopping distance, on the same road
(vnnlib-version <2.0>)
(declare-network slow
  (declare-input S real [1,2])
  (declare-output D real [1,1]))
(declare-network fast
  (equal-to slow)
  (declare-input T real [1,2])
  (declare-output E real [1,1]))
(assert (and (>= S[0,0] 0.0) (<= T[0,0] 1.0)))
(assert (>= T[0,0] (+ S[0,0] 0.1)))
(assert (== S[0,1] T[0,1]))
(assert (and (>= S[0,1] 0.0) (<= S[0,1] 1.0)))
(assert (<= E[0,0] (- D[0,0] 0.01)))
"""


def close(gap: str) -> str:
    """The inputs where the two networks differ by ``gap`` or more."""
    return f"""; two networks that differ by {gap} or more
(vnnlib-version <2.0>)
(declare-network exact
  (declare-input S real [1,2])
  (declare-output D real [1,1]))
(declare-network coarse
  (isomorphic-to exact)
  (declare-input T real [1,2])
  (declare-output E real [1,1]))
(assert (== S[0,0] T[0,0]))
(assert (== S[0,1] T[0,1]))
(assert (and (>= S[0,0] 0.0) (<= S[0,0] 1.0) (>= S[0,1] 0.0) (<= S[0,1] 1.0)))
(assert (or (>= (- E[0,0] D[0,0]) {gap}) (>= (- D[0,0] E[0,0]) {gap})))
"""


def build(folder: Path):
    """Write the files in ``folder/onnx`` and make the certificates that refer to them."""
    files = folder / "onnx"
    files.mkdir(exist_ok=True)
    for name in ("small_cnn", "stopping", "stopping_coarse"):
        shutil.copyfile(MODELS / f"{name}.onnx", files / f"{name}.onnx")
    # the same file with another operator, whose name is as long
    model = (files / "small_cnn.onnx").read_bytes()
    (files / "small_cnn_selu.onnx").write_bytes(model.replace(b"Relu", b"Selu"))
    for name, text in (("small_cnn_50th", robust("0.02")), ("small_cnn_5th", robust("0.2")),
                       ("stopping_faster", FASTER), ("stopping_close", close("0.1")),
                       ("stopping_near", close("0.05")), ("stopping_closer", close("0.001"))):
        (files / f"{name}.vnnlib").write_text(text)

    def prove(nets, prop, name):
        if isinstance(nets, dict):
            nets = {k: files / f"{v}.onnx" for k, v in nets.items()}
        else:
            nets = files / f"{nets}.onnx"
        return onnx_vnnlib_proof_certificate(nets, files / f"{prop}.vnnlib", folder=folder,
                                             name=name)

    cnn = prove("small_cnn", "small_cnn_50th", "Residual CNN, images within 1/50 keep their class")
    faster = prove({"slow": "stopping", "fast": "stopping"}, "stopping_faster",
                   "Stopping distance, one network twice: faster is not shorter")
    both = {"exact": "stopping", "coarse": "stopping_coarse"}
    near = prove(both, "stopping_close", "Stopping distance, rounded weights: within 0.1")
    twins = prove(both, "stopping_near", "Stopping distance, rounded weights: within 0.05")
    try:
        prove(both, "stopping_closer", "")
        cex = None
    except OnnxVnnlibCounterexample as err:
        cex = err

    def changed(cert, name, edit):
        out = copy.deepcopy(cert)
        out["name"] = name
        edit(out)
        return out

    def refer(cert, key, file):
        import hashlib
        cert[key].update(file=f"onnx/{file}",
                         sha256=hashlib.sha256((files / file).read_bytes()).hexdigest())

    good = {"onnx_vnnlib_proof_cnn": cnn, "onnx_vnnlib_proof_faster": faster,
            "onnx_vnnlib_proof_close": near, "onnx_vnnlib_proof_twins": twins}
    bad = {
        "onnx_vnnlib_proof_cnn_wider": changed(
            cnn, "The proof for 1/50, images within 1/5",
            lambda c: refer(c, "property", "small_cnn_5th.vnnlib")),
        "onnx_vnnlib_proof_cnn_other_file": changed(
            cnn, "Another file than the one named",
            lambda c: c["networks"][0]["onnx"].update(sha256="0" * 64)),
        "onnx_vnnlib_proof_cnn_operator": changed(
            cnn, "The operator Selu", lambda c: refer(c["networks"][0], "onnx",
                                                      "small_cnn_selu.onnx")),
        "onnx_vnnlib_proof_close_no_splits": changed(
            faster, "The leaves alone", lambda c: c.update(
                proofs=[[{"ranges": True}, {"backward": [{}]}] for _ in c["proofs"]])),
        "onnx_vnnlib_proof_twins_missing": changed(
            twins, "Without the twins", lambda c: c.pop("twins")),
    }
    return good, bad, cex


def main() -> int:
    write = "--write" in sys.argv
    with tempfile.TemporaryDirectory() as tmp:
        folder = OUT if write else Path(tmp)
        good, bad, cex = build(folder)
        for name, c in good.items():
            leaves = sum("backward" in s for p in c["proofs"] for s in p)
            print(f"{name}: {len(c['proofs'])} disjuncts, {leaves} leaves")
        ok_all = cex is not None
        print(f"within 0.001: {cex}")
        results = check(list(good.values()) + list(bad.values()), base=folder)
        names = list(good) + [f"(should fail) {k}" for k in bad]
        for name, res in zip(names, results):
            print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
            ok_all &= res.ok != name.startswith("(should fail)")
        if write:
            for prefix, certs in (("valid", good), ("invalid", bad)):
                for name, c in certs.items():
                    (OUT / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
            print(f"\nwrote certificates to {OUT.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

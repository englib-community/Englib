#!/usr/bin/env python3
"""A radius for a classifier of any size, from its answers to noisy images. All data are invented.

The convolutional network of ``cnn_proof.py`` stands for a classifier too large to be proved: here it
is only asked for answers. An image with random noise added is shown to it 100,000 times. The
*smoothed* classifier gives the most frequent answer. If one class comes often enough, no image
close to this one can have another most frequent answer (randomized smoothing).

- ``smoothing-radius``: at confidence 0.999, the class is kept for every image within a Euclidean
  distance of 1.82 in the 36 pixels (noise of standard deviation 0.5). The class is chosen from a first
  set of samples, and counted in a second one.
- The claim is weaker than a proof of the network: it holds with a confidence, for the smoothed
  classifier, and it trusts the samples. But it needs no weights, and its cost does not depend on the
  size of the network.
- refused: a radius 10 % larger from the same samples.

Usage:
    python3 smoothed_classifier.py            # build, check, print a summary
    python3 smoothed_classifier.py --write    # also refresh examples/certificates/

Question: How far may an input move before a large classifier changes its answer?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from cnn_proof import IMAGE, NODES
from englib_cert import (ENGLIB_HOME, check, smoothing_counts, smoothing_radius_certificate)
from englib_cert._graph_backward import Graph
from englib_cert.neural_net import _expand

SIGMA, RISK = F(1, 2), F(1, 1000)
FIRST, SAMPLES = 1000, 100_000
_NET = Graph(_expand(NODES, len(IMAGE)), IMAGE, IMAGE)


def classify(images):
    """The classes of a batch of images: any function would do."""
    return _NET.run(images)[-1].argmax(-1)


first = smoothing_counts(classify, IMAGE, float(SIGMA), FIRST, seed=1)
CLASS = max(first, key=first.get)
HITS = smoothing_counts(classify, IMAGE, float(SIGMA), SAMPLES, seed=2)[CLASS]
PROOF = smoothing_radius_certificate(samples=SAMPLES, hits=HITS, sigma=SIGMA, risk=RISK,
                                     name=f"ONNX small_cnn smoothed, class {CLASS}")
GOOD = {"smoothing_radius_cnn": PROOF}
BAD = {"smoothing_radius_cnn_wide": dict(PROOF, radius=str(F(str(PROOF["radius"])) * F(11, 10)),
                                         name="A radius 10 % larger")}


def main() -> int:
    print(f"class {CLASS}: {HITS} of {SAMPLES} noisy images; another answer at most "
          f"{float(F(str(PROOF['bound']))):.4f} of the time, radius {PROOF['radius']}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

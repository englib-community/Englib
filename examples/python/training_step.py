#!/usr/bin/env python3
"""Did the training code take the step it says it took? Invented data.

A small network that estimates the deflection of a part from two loads is trained in ordinary
floating point. The certificate holds the weights before and after one step, the batch and the
learning rate. The checker recomputes the gradient in exact arithmetic and compares.

Cases:
* ``correct``: certified: the stored weights are the step of gradient descent, within rounding;
* ``summed`` (a common bug): the training code adds the gradients of the batch where it should
  average them: refused.

Usage:
    python3 training_step.py            # build, check, print a summary
    python3 training_step.py --write    # also refresh examples/certificates/

Question: Does my training code update the weights as it claims to?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys

from englib_cert import ENGLIB_HOME, check, training_step_certificate

#: two inputs, three hidden neurons, one output
LAYERS = [([[0.8, -0.3], [0.2, 0.9], [-0.5, 0.4]], [0.1, -0.2, 0.3]),
          ([[0.7, -0.6, 0.2]], [0.05])]
INPUTS = [[1.0, 0.5], [0.3, 1.2], [1.5, 0.2], [0.7, 0.7]]
TARGETS = [[0.9], [0.4], [1.1], [0.6]]
RATE = 0.05


def step(layers, divide_by):
    """One step of gradient descent in floating point, by backpropagation."""
    sums = [([[0.0] * len(w[0]) for _ in w], [0.0] * len(w)) for w, _ in layers]
    for x, t in zip(INPUTS, TARGETS):
        values, pres = [x], []
        for i, (weights, bias) in enumerate(layers):
            z = [sum(a * b for a, b in zip(row, values[-1])) + c
                 for row, c in zip(weights, bias)]
            pres.append(z)
            values.append([max(0.0, v) for v in z] if i + 1 < len(layers) else z)
        delta = [y - v for y, v in zip(values[-1], t)]
        for i in reversed(range(len(layers))):
            for n, d in enumerate(delta):
                sums[i][1][n] += d
                for k, a in enumerate(values[i]):
                    sums[i][0][n][k] += d * a
            if i:
                weights = layers[i][0]
                delta = [(pres[i - 1][k] > 0) * sum(d * weights[n][k] for n, d in enumerate(delta))
                         for k in range(len(pres[i - 1]))]
    return [([[w - RATE * g / divide_by for w, g in zip(row, grow)]
              for row, grow in zip(weights, gw)],
             [b - RATE * g / divide_by for b, g in zip(bias, gb)])
            for (weights, bias), (gw, gb) in zip(layers, sums)]


def certificate(new_layers):
    return training_step_certificate(layers=LAYERS, inputs=INPUTS, targets=TARGETS, rate=RATE,
                                     new_layers=new_layers, tolerance="1/1000000000000")


def main() -> int:
    correct = certificate(step(LAYERS, len(INPUTS)))
    summed = certificate(step(LAYERS, 1))
    results = check([correct, summed])
    for name, result in zip(("correct", "summed"), results):
        print(f"{name:8} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", correct), ("invalid", summed)):
            path = ENGLIB_HOME / "examples" / "certificates"
            (path / f"{prefix}_training_step.json").write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if [r.ok for r in results] == [True, False] else 1


if __name__ == "__main__":
    sys.exit(main())

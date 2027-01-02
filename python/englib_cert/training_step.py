"""Producer of ``training-step`` certificates: one step of gradient descent on a ReLU network,
to be recomputed exactly by the checker."""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text

__all__ = ["training_step_certificate"]


def _layers(layers):
    return [{"weights": [[fraction_text(Fraction(w)) for w in row] for row in weights],
             "bias": [fraction_text(Fraction(b)) for b in bias]} for weights, bias in layers]


def _rows(rows):
    return [[fraction_text(Fraction(v)) for v in row] for row in rows]


def training_step_certificate(*, layers, inputs, targets, rate, new_layers, tolerance,
                              momentum=0, velocity=None, new_velocity=None,
                              weight_decay=0) -> dict:
    """A ``training-step`` certificate.

    ``layers`` and ``new_layers``: the network before and after the step, as ``(weights, bias)``
    per layer, ``weights`` with one row per neuron (``max(0, ·)`` between layers, not after the
    last). ``inputs``, ``targets``: the batch. The step is ``v' = momentum · v + g +
    weight_decay · w`` and ``w' = w − rate · v'``, ``g`` being the gradient of the mean over the
    batch of ``½ Σ (output − target)²``. Floating-point numbers are taken exactly;
    ``tolerance``: the largest difference allowed between a stored number and the exact one."""
    cert = {"kind": "training-step", "layers": _layers(layers), "inputs": _rows(inputs),
            "targets": _rows(targets), "rate": fraction_text(Fraction(rate)),
            "newLayers": _layers(new_layers),
            "tolerance": fraction_text(Fraction(tolerance))}
    if momentum:
        cert["momentum"] = fraction_text(Fraction(momentum))
    if velocity is not None:
        cert["velocity"] = _layers(velocity)
    if new_velocity is not None:
        cert["newVelocity"] = _layers(new_velocity)
    if weight_decay:
        cert["weightDecay"] = fraction_text(Fraction(weight_decay))
    return cert

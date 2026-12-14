"""Producers of communications certificates: queue delay (``queue-delay``), repetition codes
(``repetition-code``), ALOHA (``aloha-throughput``) and quantisation (``quantise-error``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "queue_delay_certificate",
    "repetition_code_certificate",
    "aloha_throughput_certificate",
    "quantise_error_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def queue_delay_certificate(*, arrival, service, max_delay) -> dict:
    """A ``queue-delay`` certificate: rates per second, seconds."""
    return {"kind": "queue-delay", "arrival": _q(arrival), "service": _q(service),
            "maxDelay": _q(max_delay)}


def repetition_code_certificate(*, flip, max_error) -> dict:
    """A ``repetition-code`` certificate: probabilities."""
    return {"kind": "repetition-code", "flip": _q(flip), "maxError": _q(max_error)}


def aloha_throughput_certificate(*, load, min_throughput) -> dict:
    """An ``aloha-throughput`` certificate: frames per frame time."""
    return {"kind": "aloha-throughput", "load": _q(load), "minThroughput": _q(min_throughput)}


def quantise_error_certificate(*, step, tolerance) -> dict:
    """A ``quantise-error`` certificate: the signal's unit."""
    return {"kind": "quantise-error", "step": _q(step), "tolerance": _q(tolerance)}

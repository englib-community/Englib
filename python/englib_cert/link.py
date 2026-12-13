"""Producers of communication link certificates: radio link budget (``radio-link``), bit rate
(``nyquist-rate``) and sliding window (``link-window``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "radio_link_certificate",
    "nyquist_rate_certificate",
    "link_window_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def radio_link_certificate(*, power, gain_tx, gain_rx, wavelength, distance, sensitivity,
                           margin) -> dict:
    """A ``radio-link`` certificate (Friis, free space): W, linear gains, m, m, W, linear
    margin."""
    return {"kind": "radio-link", "power": _q(power), "gainTx": _q(gain_tx),
            "gainRx": _q(gain_rx), "wavelength": _q(wavelength), "distance": _q(distance),
            "sensitivity": _q(sensitivity), "margin": _q(margin)}


def nyquist_rate_certificate(*, bandwidth, bits_per_symbol, bit_rate) -> dict:
    """A ``nyquist-rate`` certificate: Hz, whole bits per symbol, bit/s."""
    return {"kind": "nyquist-rate", "bandwidth": _q(bandwidth),
            "bitsPerSymbol": int(bits_per_symbol), "bitRate": _q(bit_rate)}


def link_window_certificate(*, window, propagation_delay, frame_time, min_utilization) -> dict:
    """A ``link-window`` certificate: frames, s, s, a fraction."""
    return {"kind": "link-window", "window": _q(window),
            "propagationDelay": _q(propagation_delay), "frameTime": _q(frame_time),
            "minUtilization": _q(min_utilization)}

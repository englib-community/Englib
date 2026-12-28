"""Producer of ``print-program`` certificates: a program for a filament printer stays in the build
volume and within the limits of the printer, at every point of every move. The checker reads the
G-code itself; this module puts the program and the printer into the certificate."""

from __future__ import annotations

import hashlib

from ._common import exact_number, fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["print_program_certificate"]


def _n(x):
    """A number of the certificate, exact (``"0.68"`` stays 0.68, a float is read as written)."""
    return fraction_text(exact_number(x))


def _point(p) -> list:
    return [_n(v) for v in p]


def print_program_certificate(program: str, *, start, home, volume, max_feed, filament_diameter,
                              max_flow, max_hotend, max_bed, min_extrusion_temp, max_retraction,
                              tie_to_file: bool = True) -> dict:
    """A ``print-program`` certificate.

    ``program``: the text of the G-code. ``start``: where the nozzle is before the first line;
    ``home``: where ``G28`` brings it. ``volume``: ``(lowest, highest)`` corner of the build volume.
    ``max_feed`` in mm/min, ``filament_diameter`` in mm, ``max_flow`` in mm³/s, the temperatures
    in degrees (``min_extrusion_temp``: the lowest at which the firmware lets the nozzle extrude),
    ``max_retraction`` in mm of filament. All lengths in mm, with at most three decimals. With
    ``tie_to_file`` the certificate holds the SHA-256 of the program text."""
    cert = {"kind": "print-program", "unit": "mm", "program": program, "start": _point(start),
            "home": _point(home),
            "printer": {"volume": {"min": _point(volume[0]), "max": _point(volume[1])},
                        "maxFeed": _n(max_feed), "filamentDiameter": _n(filament_diameter),
                        "maxFlow": _n(max_flow), "maxHotend": _n(max_hotend),
                        "maxBed": _n(max_bed), "minExtrusionTemp": _n(min_extrusion_temp),
                        "maxRetraction": _n(max_retraction)}}
    if tie_to_file:
        cert["programSha256"] = hashlib.sha256(program.encode("utf-8")).hexdigest()
    return cert

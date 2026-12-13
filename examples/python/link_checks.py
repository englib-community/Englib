#!/usr/bin/env python3
"""Certify three claims about communication links. All data are invented.

1. **Radio hop**: 0.1 W sent, two antennas of gain 100 (20 dBi), wavelength 0.125 m (about
   2.4 GHz), 10 km apart: the receiver gets at least its sensitivity (1e-11 W) times a fade
   margin of 10, in free space.
2. **Modem**: a 3100 Hz telephone channel with 16 levels (4 bits per symbol) carries
   24000 bit/s under Nyquist's limit.
3. **Satellite link**: 1000-byte frames at 1 Mbit/s (8 ms each), 0.25 s one way: a window of
   64 frames keeps the link always busy.

Cases:
* ``radio_hop``, ``modem``, ``satellite``: certified;
* ``radio_40km`` (tampered): 40 km: refused (four times the distance, sixteen times less
  power);
* ``modem_8_levels`` (tampered): 3 bits per symbol: refused, with the bandwidth needed;
* ``satellite_window_7`` (tampered): a window of 7 frames: refused, with the window needed.

Usage:
    python3 link_checks.py            # build, check, print a summary
    python3 link_checks.py --write    # also refresh examples/certificates/

Question: Does my radio link close, does my channel carry the bit rate, is my window big
    enough?
Topic: Communications
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, link_window_certificate, nyquist_rate_certificate,
                         radio_link_certificate)


def main() -> int:
    radio = radio_link_certificate(power="0.1", gain_tx=100, gain_rx=100, wavelength="0.125",
                                   distance=10000, sensitivity="1e-11", margin=10)
    modem = nyquist_rate_certificate(bandwidth=3100, bits_per_symbol=4, bit_rate=24000)
    sat = link_window_certificate(window=64, propagation_delay="0.25", frame_time="0.008",
                                  min_utilization=1)
    good = {"radio_hop": radio, "modem": modem, "satellite": sat}
    bad = {}
    c = copy.deepcopy(radio)
    c["distance"] = {"num": 40000, "den": 1}
    bad["radio_40km"] = c
    c = copy.deepcopy(modem)
    c["bitsPerSymbol"] = 3
    bad["modem_8_levels"] = c
    c = copy.deepcopy(sat)
    c["window"] = {"num": 7, "den": 1}
    bad["satellite_window_7"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:30s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_link_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

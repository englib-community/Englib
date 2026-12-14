#!/usr/bin/env python3
"""Certify four communications claims. All data are invented.

1. **Router port**: 800 packets/s into a 1000 packets/s link: at most 5 ms on average.
2. **Telemetry bit**: each copy flips with probability 0.01: the vote fails at most 3 × 10⁻⁴.
3. **Sensor channel**: pure ALOHA at an offered load of 0.5: at least 0.18.
4. **Audio samples**: rounded to 0.01: within 0.005.

Cases:
* ``router``, ``telemetry``, ``sensors``, ``audio``: certified;
* ``router_busy`` (tampered): 900 packets/s: refused;
* ``telemetry_noisy`` (tampered): flips with probability 0.02: refused;
* ``sensors_crowded`` (tampered): offered load 1.5: refused;
* ``audio_coarse`` (tampered): rounded to 0.012: refused.

Usage:
    python3 network_checks.py            # build, check, print a summary
    python3 network_checks.py --write    # also refresh examples/certificates/

Question: How long do packets wait, how reliable is my coded bit, how much gets through a shared
    channel, how fine is my rounding?
Topic: Communications
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, aloha_throughput_certificate,
                         quantise_error_certificate, queue_delay_certificate,
                         repetition_code_certificate)


def main() -> int:
    router = queue_delay_certificate(arrival=800, service=1000, max_delay="0.005")
    telemetry = repetition_code_certificate(flip="0.01", max_error="0.0003")
    sensors = aloha_throughput_certificate(load="0.5", min_throughput="0.18")
    audio = quantise_error_certificate(step="0.01", tolerance="0.005")
    good = {"router": router, "telemetry": telemetry, "sensors": sensors, "audio": audio}
    bad = {}
    c = copy.deepcopy(router)
    c["arrival"] = {"num": 900, "den": 1}
    bad["router_busy"] = c
    c = copy.deepcopy(telemetry)
    c["flip"] = {"num": 2, "den": 100}
    bad["telemetry_noisy"] = c
    c = copy.deepcopy(sensors)
    c["load"] = {"num": 3, "den": 2}
    bad["sensors_crowded"] = c
    c = copy.deepcopy(audio)
    c["step"] = {"num": 12, "den": 1000}
    bad["audio_coarse"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_network_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

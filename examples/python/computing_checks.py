#!/usr/bin/env python3
"""Certify three computing claims. All data are invented.

1. **Simulation**: 95% of the work in parallel on 16 processors: at least 9 times faster.
2. **Converter**: 12 bits over 3.3 V: a step of at most 1 mV.
3. **Quantum circuit**: 100 gates failing with probability 0.001: succeeds at least 90% of the
   time.

Cases:
* ``simulation``, ``converter``, ``circuit``: certified;
* ``simulation_serial`` (tampered): 90% parallel: refused;
* ``converter_wide`` (tampered): over 5 V: refused;
* ``circuit_noisy`` (tampered): gates failing with probability 0.002: refused.

Usage:
    python3 computing_checks.py            # build, check, print a summary
    python3 computing_checks.py --write    # also refresh examples/certificates/

Question: How much faster on more processors, how fine is my converter, how deep can my quantum
    circuit be?
Topic: Electronics
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, adc_resolution_certificate,
                         amdahl_speedup_certificate, gate_budget_certificate)


def main() -> int:
    simulation = amdahl_speedup_certificate(parallel="0.95", processors=16, min_speedup=9)
    converter = adc_resolution_certificate(full_scale="3.3", bits=12, max_step="0.001")
    circuit = gate_budget_certificate(gates=100, error_rate="0.001", min_success="0.9")
    good = {"simulation": simulation, "converter": converter, "circuit": circuit}
    bad = {}
    c = copy.deepcopy(simulation)
    c["parallel"] = {"num": 9, "den": 10}
    bad["simulation_serial"] = c
    c = copy.deepcopy(converter)
    c["fullScale"] = {"num": 5, "den": 1}
    bad["converter_wide"] = c
    c = copy.deepcopy(circuit)
    c["errorRate"] = {"num": 2, "den": 1000}
    bad["circuit_noisy"] = c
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
                (out / f"{prefix}_computing_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

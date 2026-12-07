#!/usr/bin/env python3
"""A binary counter and a Gray-code counter: the same count at every clock step after reset?

Two 4-bit counters with an enable input ``en``. Both show the count in binary on q[0..3]:

* the first stores the count in binary;
* the second stores it in Gray code (one bit changes per step, as in many low-power and
  clock-crossing designs) and turns it back into binary at its outputs.

Their flip-flops hold different values, so they cannot be compared flip-flop by flip-flop.
Instead the checker proves, by k-induction, that from reset (all flip-flops 0) they show the
same count at every clock step, for every sequence of ``en``:

* base: the outputs agree in the first k steps after reset;
* step: k steps that agree are always followed by one that agrees.

Both are SAT proofs from CaDiCaL, checked by Lean. Here k = 1 is enough.

Refused:
* the Gray counter with one flip-flop reset to 1: the solver finds an input sequence where the
  two differ, so there is no certificate; the example prints it;
* the right proofs with the wrong reset value written into the certificate.

Usage:
    python3 logic_equivalence_counters.py            # build, check, print a summary
    python3 logic_equivalence_counters.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, NotEquivalent, check, logic_equivalence_certificate,
                         logic_schematic_certificate)

N = 4
OUTPUTS = [f"q[{i}]" for i in range(N)]


def adder(gates, bits, prefix):
    """bits + en (an incrementer); returns the sum nets."""
    carry, out = "en", []
    for i, b in enumerate(bits):
        gates += [(f"{prefix}X{i}", "xor", [b, carry], f"{prefix}s{i}"),
                  (f"{prefix}A{i}", "and", [b, carry], f"{prefix}c{i}")]
        out.append(f"{prefix}s{i}")
        carry = f"{prefix}c{i}"
    return out


def binary():
    """The count in binary: q = state; next = state + en."""
    gates = []
    nxt = adder(gates, [f"b{i}" for i in range(N)], "")
    for i in range(N):
        gates.append((f"Q{i}", "buf", [f"b{i}"], f"q[{i}]"))
    ffs = [(f"FF{i}", nxt[i], f"b{i}", 0) for i in range(N)]
    return logic_schematic_certificate(inputs=["en"], outputs=OUTPUTS, gates=gates,
                                       flip_flops=ffs)


def gray(init=(0, 0, 0, 0)):
    """The count in Gray code: decoded to binary (b3 = g3, b_i = b_(i+1) xor g_i), incremented,
    encoded again (g_i = b_i xor b_(i+1))."""
    gates = [(f"D{N - 1}", "buf", [f"g{N - 1}"], f"q[{N - 1}]")]
    for i in reversed(range(N - 1)):
        gates.append((f"D{i}", "xor", [f"q[{i + 1}]", f"g{i}"], f"q[{i}]"))
    s = adder(gates, OUTPUTS, "n")
    for i in range(N - 1):
        gates.append((f"E{i}", "xor", [s[i], s[i + 1]], f"h{i}"))
    gates.append((f"E{N - 1}", "buf", [s[N - 1]], f"h{N - 1}"))
    ffs = [(f"G{i}", f"h{i}", f"g{i}", init[i]) for i in range(N)]
    return logic_schematic_certificate(inputs=["en"], outputs=OUTPUTS, gates=gates,
                                       flip_flops=ffs)


def main() -> int:
    cert = logic_equivalence_certificate(binary(), gray(), depth="auto",
                                         source="4-bit binary and Gray-code counters")
    print(f"k = {cert['depth']}; proofs of {len(cert['proof'].splitlines())} and "
          f"{len(cert['stepProof'].splitlines())} lines")
    good = {"logic_equivalence_counters": cert}
    try:
        logic_equivalence_certificate(binary(), gray(init=(0, 1, 0, 0)), depth=1)
        print("UNEXPECTED: the wrong reset got a certificate")
        return 1
    except NotEquivalent as err:
        print(f"Gray counter reset to 0010: no certificate; {err}")
    wrong = json.loads(json.dumps(cert))
    wrong["right"]["flipFlops"][1]["init"] = 1
    bad = {"logic_equivalence_counters_wrong_reset": wrong}
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", good), ("invalid", bad)):
            for name, c in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

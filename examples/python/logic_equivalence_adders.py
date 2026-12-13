#!/usr/bin/env python3
"""Do these two 16-bit adders always give the same sum?

Two netlists with the same inputs (a[0..15], b[0..15] and the carry-in cin) and outputs
(s[0..15] and the carry-out cout):

* a ripple-carry adder: 16 full adders in a chain (simple, slow);
* a Kogge-Stone adder: the carries computed in parallel, in 4 levels (fast, as in processors).
  It lists its inputs and outputs in another order; the checker matches them by name.

There are 33 inputs, so a truth table would have 8 589 934 592 rows. Instead, a SAT solver
(CaDiCaL, which comes with Lean) shows that no input makes them differ, and writes a proof. The
Lean checker builds the formula itself and checks the proof: the solver is not trusted.

Proved: for every input, the two adders give the same 17 outputs.

Also: a 64-bit parity check (is the number of 1s odd?) written as one 64-input XOR gate, against
a tree of 2-input XOR gates. The checker splits the wide gate into a chain through helper
variables, so the formula stays small (about 4 clauses per input, not 2^64).

Refused:
* a Kogge-Stone adder with one wire wrong (one carry step takes the wrong earlier bit). The
  solver finds an input where the two differ, so there is no certificate; the example prints the
  input;
* a certificate that pairs the ripple-carry adder with the wrong adder, using the proof made for
  the right one: the proof does not fit, and the checker refuses it.

Usage:
    python3 logic_equivalence_adders.py            # build, check, print a summary
    python3 logic_equivalence_adders.py --write    # also refresh examples/certificates/

Topic: Logic circuits
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, NotEquivalent, check, logic_equivalence_certificate,
                         logic_schematic_certificate)

N = 16
INPUTS = [f"a[{i}]" for i in range(N)] + [f"b[{i}]" for i in range(N)] + ["cin"]
OUTPUTS = [f"s[{i}]" for i in range(N)] + ["cout"]


def netlist(gates, inputs=None, outputs=None):
    """A netlist with the adder's inputs and outputs."""
    return logic_schematic_certificate(inputs=inputs or INPUTS, outputs=outputs or OUTPUTS,
                                       gates=gates)


def ripple():
    """16 full adders in a chain."""
    gates, c = [], "cin"
    for i in range(N):
        a, b = f"a[{i}]", f"b[{i}]"
        cout = "cout" if i == N - 1 else f"c{i + 1}"
        gates += [(f"X{i}", "xor", [a, b], f"p{i}"), (f"S{i}", "xor", [f"p{i}", c], f"s[{i}]"),
                  (f"G{i}", "and", [a, b], f"g{i}"), (f"T{i}", "and", [f"p{i}", c], f"t{i}"),
                  (f"C{i}", "or", [f"g{i}", f"t{i}"], cout)]
        c = cout
    return netlist(gates)


def kogge_stone(bug=False):
    """The carries in parallel: after the levels d = 1, 2, 4, 8, G_i and P_i say whether bits
    0..i generate or pass on a carry. With ``bug``, one step takes the wrong earlier bit."""
    gates = []
    G = {i: f"g{i}" for i in range(N)}
    P = {i: f"p{i}" for i in range(N)}
    for i in range(N):
        gates += [(f"G{i}", "and", [f"a[{i}]", f"b[{i}]"], G[i]),
                  (f"P{i}", "xor", [f"a[{i}]", f"b[{i}]"], P[i])]
    d = 1
    while d < N:
        G2, P2 = dict(G), dict(P)
        for i in range(d, N):
            j = i - d
            if bug and d == 4 and i == 9:
                j = i - d + 1                            # the wrong wire
            gates += [(f"A{d}_{i}", "and", [P[i], G[j]], f"pg{d}_{i}"),
                      (f"O{d}_{i}", "or", [G[i], f"pg{d}_{i}"], f"G{d}_{i}"),
                      (f"Q{d}_{i}", "and", [P[i], P[j]], f"P{d}_{i}")]
            G2[i], P2[i] = f"G{d}_{i}", f"P{d}_{i}"
        G, P, d = G2, P2, 2 * d
    carry = {0: "cin"}
    for i in range(N):
        out = "cout" if i == N - 1 else f"c{i + 1}"
        gates += [(f"K{i}", "and", [P[i], "cin"], f"k{i}"),
                  (f"C{i}", "or", [G[i], f"k{i}"], out)]
        carry[i + 1] = out
    for i in range(N):
        gates.append((f"S{i}", "xor", [f"p{i}", carry[i]], f"s[{i}]"))
    # Listed in another order (b before a, carry-out first): matched by name.
    return netlist(gates, INPUTS[N:2 * N] + INPUTS[:N] + ["cin"], ["cout"] + OUTPUTS[:N])


PARITY = 64


def parity_wide():
    """One XOR gate over all the bits."""
    bits = [f"d[{i}]" for i in range(PARITY)]
    return logic_schematic_certificate(inputs=bits, outputs=["odd"],
                                       gates=[("P", "xor", bits, "odd")])


def parity_tree():
    """A balanced tree of 2-input XOR gates."""
    level, gates, k = [f"d[{i}]" for i in range(PARITY)], [], 0
    while len(level) > 1:
        nxt = []
        for a, b in zip(level[::2], level[1::2]):
            out = "odd" if len(level) == 2 else f"t{k}"
            gates.append((f"T{k}", "xor", [a, b], out))
            nxt.append(out)
            k += 1
        level = nxt
    return logic_schematic_certificate(inputs=[f"d[{i}]" for i in range(PARITY)],
                                       outputs=["odd"], gates=gates)


def main() -> int:
    good = {"logic_equivalence_adders": logic_equivalence_certificate(
        ripple(), kogge_stone(), source="16-bit ripple-carry and Kogge-Stone adders")}
    print(f"proof: {len(good['logic_equivalence_adders']['proof'].splitlines())} lines")
    good["logic_equivalence_parity"] = logic_equivalence_certificate(
        parity_wide(), parity_tree(), source="64-bit parity: one wide XOR and a tree")
    try:
        logic_equivalence_certificate(ripple(), kogge_stone(bug=True))
        print("UNEXPECTED: the wrong adder got a certificate")
        return 1
    except NotEquivalent as err:
        print(f"wrong Kogge-Stone adder: no certificate; {err}")
    wrong = dict(good["logic_equivalence_adders"])
    wrong["right"] = {k: v for k, v in kogge_stone(bug=True).items()
                      if k in ("inputs", "outputs", "gates")}
    bad = {"logic_equivalence_adders_wrong_proof": wrong}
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

#!/usr/bin/env python3
"""A multiplier and an adder: do the output bits compute the product and the sum?

SAT solvers find multipliers very hard: two 12-bit multipliers built differently already take
minutes, and 64-bit ones are out of reach. Englib proves them by algebra instead
(``logic-arithmetic`` certificates). Every gate is a small polynomial that holds on 0/1 values
(AND: ``a·b``, XOR: ``a + b − 2·a·b``). Starting from ``output word − a · b``, the checker
replaces each gate's output by its polynomial, from the outputs back to the inputs. If the
result is 0, the formula holds for every input.

Replacing gate by gate makes the polynomials grow very fast. The producer therefore finds the
full and half adders and gives one rule for each: ``sum = a + b + carry_in − 2·carry_out``.
Englib checks every rule on the adder's few gates (all 8 input values). Then the carries
cancel between neighbouring adders, and the polynomials stay small: about ``2·n²`` terms for
an ``n``-bit multiplier.

Proved here:
* an 8 × 8 array multiplier (AND gates and rows of adders): ``p = a · b``, exactly;
* a 16-bit ripple-carry adder without its carry out: ``s = a + b + cin`` modulo ``2^16``.

Refused:
* the multiplier with two output bits swapped in the formula;
* the multiplier certificate with a wrong rule (carry weight 1 instead of 2).

Usage:
    python3 logic_arithmetic_multipliers.py            # build, check, print a summary
    python3 logic_arithmetic_multipliers.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)

from englib_cert import (ENGLIB_HOME, adder_spec, bits, check, logic_arithmetic_certificate,
                         multiplier_spec)

BITS = 8          # multiplier width
ADDER_BITS = 16   # adder width


def array_multiplier(n):
    """An ``n × n`` array multiplier: AND gates for the partial products, then one row of
    half and full adders per bit of ``b``."""
    gates = []

    def gate(op, ins):
        out = f"t{len(gates)}"
        gates.append({"id": f"g{len(gates)}", "type": op, "inputs": ins, "output": out})
        return out

    def half(a, b):
        return gate("xor", [a, b]), gate("and", [a, b])

    def full(a, b, c):
        x = gate("xor", [a, b])
        return gate("xor", [x, c]), gate("or", [gate("and", [a, b]), gate("and", [x, c])])

    pp = [[gate("and", [f"a[{i}]", f"b[{j}]"]) for i in range(n)] for j in range(n)]
    out, row = [pp[0][0]], pp[0][1:] + [None]
    for j in range(1, n):
        carry, new = None, []
        for i in range(n):
            x, y = pp[j][i], row[i]
            if y is None and carry is None:
                s = x
            elif y is None:
                s, carry = half(x, carry)
            elif carry is None:
                s, carry = half(x, y)
            else:
                s, carry = full(x, y, carry)
            new.append(s)
        out.append(new[0])
        row = new[1:] + [carry]
    out += row
    for i, o in enumerate(out):
        gates.append({"id": f"o{i}", "type": "buf", "inputs": [o], "output": f"p[{i}]"})
    return {"inputs": bits("a", n) + bits("b", n), "outputs": bits("p", 2 * n), "gates": gates}


def ripple_adder(n):
    """An ``n``-bit ripple-carry adder with carry in; the carry out is not an output."""
    gates, carry = [], "cin"
    for i in range(n):
        a, b = f"a[{i}]", f"b[{i}]"
        gates += [{"id": f"x{i}", "type": "xor", "inputs": [a, b], "output": f"x{i}"},
                  {"id": f"s{i}", "type": "xor", "inputs": [f"x{i}", carry],
                   "output": f"s[{i}]"},
                  {"id": f"g{i}", "type": "and", "inputs": [a, b], "output": f"g{i}"},
                  {"id": f"h{i}", "type": "and", "inputs": [f"x{i}", carry], "output": f"h{i}"},
                  {"id": f"c{i}", "type": "or", "inputs": [f"g{i}", f"h{i}"], "output": f"c{i}"}]
        carry = f"c{i}"
    return {"inputs": bits("a", n) + bits("b", n) + ["cin"], "outputs": bits("s", n),
            "gates": gates}


def main() -> int:
    a, b, p = bits("a", BITS), bits("b", BITS), bits("p", 2 * BITS)
    mult = logic_arithmetic_certificate(array_multiplier(BITS), *multiplier_spec(a, b, p),
                                        source=f"{BITS} x {BITS} array multiplier")
    rules = sum("rule" in s for s in mult["steps"])
    print(f"multiplier: {len(mult['netlist']['gates'])} gates, {rules} adder rules")
    adder = logic_arithmetic_certificate(
        ripple_adder(ADDER_BITS),
        *adder_spec(bits("a", ADDER_BITS), bits("b", ADDER_BITS), bits("s", ADDER_BITS), "cin"),
        modulus_bits=ADDER_BITS, source=f"{ADDER_BITS}-bit ripple-carry adder")
    good = {"logic_arithmetic_multiplier": mult, "logic_arithmetic_adder": adder}
    swapped = json.loads(json.dumps(mult))
    nets = swapped["lhs"][0]["words"][0]["nets"]
    nets[1], nets[2] = nets[2], nets[1]
    bad_rule = json.loads(json.dumps(mult))
    rule = next(s["rule"] for s in bad_rule["steps"] if "rule" in s)
    rule["poly"][-1]["coeff"] = -1
    bad = {"logic_arithmetic_multiplier_swapped_bits": swapped,
           "logic_arithmetic_multiplier_wrong_rule": bad_rule}
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:150]}")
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

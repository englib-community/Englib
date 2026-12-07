"""``logic-arithmetic`` certificates: a netlist computes a formula over words of bits.

The certificate holds the netlist and the formula; Englib proves the formula by algebra
(backward rewriting, ``Netlist.Arith.arith_sound``). No solver is needed on this side.
"""

from __future__ import annotations

__all__ = ["word", "bits", "logic_arithmetic_certificate", "multiplier_spec", "adder_spec",
           "adder_steps"]

from .equivalence import _eval, _number

_XOR3 = (0, 1, 1, 0, 1, 0, 0, 1)
_MAJ3 = (0, 0, 0, 1, 0, 1, 1, 1)
_XOR2 = (0, 1, 1, 0)
_AND2 = (0, 0, 0, 1)


def bits(name, n):
    """The nets ``name[0]`` … ``name[n-1]``, least significant first."""
    return [f"{name}[{i}]" for i in range(n)]


def word(nets, signed=False):
    """A word of bits (least significant first); ``signed``: two's complement."""
    w = {"nets": list(nets)}
    if signed:
        w["signed"] = True
    return w


def _term(t):
    if isinstance(t, dict):
        return t
    coeff, words = t
    return {"coeff": coeff, "words": [w if isinstance(w, dict) else word(w) for w in words]}


def multiplier_spec(a, b, p, signed=False):
    """``p = a · b`` (``a``, ``b``, ``p``: lists of nets, least significant first)."""
    return [(1, [word(p, signed)])], [(1, [word(a, signed), word(b, signed)])]


def adder_spec(a, b, s, cin=None):
    """``s = a + b (+ cin)`` (``s`` may include the carry out as its last bit)."""
    rhs = [(1, [word(a)]), (1, [word(b)])]
    if cin is not None:
        rhs.append((1, [word([cin])]))
    return [(1, [word(s)])], rhs


def _cuts(base, gates, size=3, keep=12):
    """Small cuts of every net, with their truth tables: for net ``y``, a list of
    (leaves, table), where ``table[i]`` is the value of ``y`` when the leaves take the bits of
    ``i`` (leaf ``j`` is bit ``j``)."""
    cuts = {}
    unit = lambda v: [((v,), (0, 1))]
    for k, (op, xs) in enumerate(gates):
        y = base + k
        combos = [((), [])]
        for x in xs:
            combos = [(tuple(sorted(set(lv) | set(cl))), parts + [(cl, ct)])
                      for lv, parts in combos for cl, ct in cuts.get(x, unit(x))
                      if len(set(lv) | set(cl)) <= size][:4 * keep]
        found, seen = unit(y), set()
        for leaves, parts in combos:
            if leaves in seen:
                continue
            seen.add(leaves)
            table = []
            for i in range(2 ** len(leaves)):
                bit = {v: (i >> j) & 1 for j, v in enumerate(leaves)}
                ins = [bool(ct[sum(bit[v] << j for j, v in enumerate(cl))]) for cl, ct in parts]
                table.append(int(_eval(op, ins)))
            found.append((leaves, tuple(table)))
        cuts[y] = sorted(found, key=lambda e: len(e[0]))[:keep]
    return cuts


def _rule_holds(base, gates, leaves, cone, s, c):
    """Check ``s + 2·c = Σ leaves`` on the cone for every value of the leaves, as Englib
    does (cut tables can mix up a net that is both a leaf and computed inside)."""
    for i in range(2 ** len(leaves)):
        val = {v: bool((i >> j) & 1) for j, v in enumerate(leaves)}
        for v in sorted(cone):
            op, xs = gates[v - base]
            if any(x not in val for x in xs):
                return False
            val[v] = _eval(op, [val[x] for x in xs])
        if int(val[s]) + 2 * int(val[c]) != sum(int(val[v]) for v in leaves):
            return False
    return True


def adder_steps(netlist):
    """Steps for a ``logic-arithmetic`` certificate: find the full and half adders of the
    netlist (by the truth tables of small cuts) and replace each sum ``s`` by
    ``a + b (+ c) − 2·carry``, from the outputs back to the inputs, leaving the carries for
    the end (they cancel between neighbouring adders). With these steps the polynomials stay
    small on multipliers built from adders (AMulet-style adder rewriting).

    The steps are a hint: Englib checks every rule on its cone of gates, and any order is
    sound."""
    base, gates, _, _, names = _number(netlist)
    pairs = {}
    for y, cs in _cuts(base, gates).items():
        for leaves, table in cs:
            role = {_XOR3: "s", _MAJ3: "c", _XOR2: "s", _AND2: "c"}.get(table)
            if role and len(leaves) == len(table).bit_length() - 1:
                pairs.setdefault(leaves, {}).setdefault(role, y)
    rules, carries, inside = {}, set(), set()
    for leaves, d in sorted(pairs.items(), key=lambda e: -len(e[0])):
        s, c = d.get("s"), d.get("c")
        if s is None or c is None or s in rules or s in carries or c in rules:
            continue
        cone, stack, leafset = set(), [s, c], set(leaves)
        while stack:
            v = stack.pop()
            if v in leafset or v in cone:
                continue
            if v < base:
                break
            cone.add(v)
            stack += gates[v - base][1]
        else:
            if not _rule_holds(base, gates, leaves, cone, s, c):
                continue
            poly = [{"coeff": 1, "nets": [names[v]]} for v in leaves]
            poly.append({"coeff": -2, "nets": [names[c]]})
            rules[s] = {"poly": poly, "leaves": [names[v] for v in leaves],
                        "cone": [names[v] for v in sorted(cone)]}
            carries.add(c)
            inside |= cone - {s, c}
    steps = []
    for y in reversed(range(base, base + len(gates))):
        if y in rules:
            steps.append({"net": names[y], "rule": rules[y]})
        elif y not in carries and y not in inside:
            steps.append({"net": names[y]})
    return steps


def logic_arithmetic_certificate(netlist, lhs, rhs, *, modulus_bits=None, source=None,
                                 steps="adders"):
    """A ``logic-arithmetic`` certificate: ``netlist`` (a ``logic-schematic`` certificate or
    its parts) computes ``Σ lhs = Σ rhs``, exactly or modulo ``2**modulus_bits``.

    Each side is a list of terms ``(coeff, [word, …])``: a constant times a product of words.
    A word is a list of nets (least significant first) or ``word(nets, signed=True)``.

    ``steps="adders"`` (the default) adds the steps of ``adder_steps``, which make the check
    fast on multipliers; ``steps=None`` leaves them out."""
    keys = ("inputs", "outputs", "gates", "flipFlops")
    cert = {"kind": "logic-arithmetic"}
    if source:
        cert["source"] = source
    cert["netlist"] = {k: v for k, v in netlist.items() if k in keys}
    cert["lhs"] = [_term(t) for t in lhs]
    cert["rhs"] = [_term(t) for t in rhs]
    if modulus_bits is not None:
        cert["modulusBits"] = modulus_bits
    if steps == "adders":
        steps = adder_steps(cert["netlist"])
    if steps:
        cert["steps"] = steps
    return cert

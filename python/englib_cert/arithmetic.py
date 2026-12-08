"""``logic-arithmetic`` certificates: a netlist computes a formula over words of bits.

The certificate holds the netlist and the formula; Englib proves the formula by algebra
(backward rewriting, ``Netlist.Arith.arith_sound``). No solver is needed on this side.
"""

from __future__ import annotations

__all__ = ["word", "bits", "logic_arithmetic_certificate", "multiplier_spec", "adder_spec",
           "adder_steps", "find_final_adder", "final_adder_step"]

from .equivalence import _eval, _number, _solve, find_cadical, miter_numbered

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
    consts = {base + k for k, (op, _) in enumerate(gates) if op in ("zero", "one")}
    num = {x: i for i, x in enumerate(names)}

    def then_consts(reads):
        # a constant read by a step is replaced at once: left for the end, the terms it
        # multiplies would be expanded through the whole netlist
        return [{"net": names[x]} for x in sorted(set(reads) & consts)]
    steps = []
    for y in reversed(range(base, base + len(gates))):
        if y in rules:
            steps.append({"net": names[y], "rule": rules[y]})
            steps += then_consts(num[v] for v in rules[y]["leaves"])
        elif y not in carries and y not in inside and y not in consts:
            steps.append({"net": names[y]})
            steps += then_consts(gates[y - base][1])
    return steps


def logic_arithmetic_certificate(netlist, lhs, rhs, *, modulus_bits=None, source=None,
                                 steps="adders"):
    """A ``logic-arithmetic`` certificate: ``netlist`` (a ``logic-schematic`` certificate or
    its parts) computes ``Σ lhs = Σ rhs``, exactly or modulo ``2**modulus_bits``.

    Each side is a list of terms ``(coeff, [word, …])``: a constant times a product of words.
    A word is a list of nets (least significant first) or ``word(nets, signed=True)``.

    ``steps="adders"`` (the default) adds the steps of ``adder_steps``, which make the check
    fast on multipliers; ``steps="final-adder"`` also proves the last adder of a multiplier
    by SAT (``final_adder_step``), for fast adders that algebra alone cannot get through;
    ``steps=None`` leaves them out."""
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
    elif steps == "final-adder":
        steps = _with_final_adder(cert["netlist"])
    if steps:
        cert["steps"] = steps
    return cert


def _drivers(netlist):
    return {g["output"]: g for g in netlist["gates"]}


def _skip(d, n):
    """The net behind buffers and XORs with a constant 0."""
    while True:
        g = d.get(n)
        if g is None:
            return n
        if g["type"] == "buf":
            n = g["inputs"][0]
            continue
        if g["type"] == "xor" and len(g["inputs"]) == 2:
            u, v = g["inputs"]
            if d.get(u, {}).get("type") == "zero":
                n = v
                continue
            if d.get(v, {}).get("type") == "zero":
                n = u
                continue
        return n


def _xor2(d, n):
    g = d.get(n)
    if g is not None and g["type"] == "xor" and len(g["inputs"]) == 2:
        return tuple(_skip(d, x) for x in g["inputs"])
    return None


def _adder_at(d, outs, cout=None):
    """The adder whose sum is ``outs`` (bit 0: ``a₀ xor b₀``; bit i: ``aᵢ xor bᵢ xor carry``)
    and carry out ``cout`` (if any), with a closed cone, or None."""
    a, b = [], []
    for i, o in enumerate(outs):
        x = _xor2(d, _skip(d, o))
        if x is None:
            return None
        u, v = x
        if i > 0:
            pu, pv = _xor2(d, u), _xor2(d, v)
            # the propagate side is a 2-input XOR; the carry side, as a rule, is not
            p = pu if pu is not None and (pv is None or d[v]["type"] != "xor") else pv
            if p is None:
                return None
            u, v = p
        a.append(u)
        b.append(v)
    leaves = set(a) | set(b)
    cone, todo = set(), list(outs) + ([cout] if cout else [])
    while todo:
        n = todo.pop()
        if n in cone or n in leaves:
            continue
        g = d.get(n)
        if g is None:
            return None                       # reaches an input: not a closed adder
        cone.add(n)
        todo.extend(g["inputs"])
    found = {"a": a, "b": b, "s": list(outs), "cone": sorted(cone)}
    if cout:
        found["cout"] = cout
    return found


def final_adder_candidates(netlist, outs=None):
    """The adders that synthesis tools may have put at the end of a multiplier, most likely
    first: the sum is the nets ``outs`` (default: the outputs) from some bit ``k`` up (the
    bits below ``k`` are finished earlier). When the product cannot overflow, the tool may
    have simplified the top column: the top bit is then the adder's carry out, alone or
    combined with another carry, and the adder ends one bit lower with a carry out. Each
    candidate is ``{"a", "b", "s", "cone", "offset": k}`` and maybe ``"cout"`` (net names; ``cone``: the
    gate outputs between the words and the outputs). They are only guesses: Englib proves
    the one used with a SAT proof (``final_adder_step``)."""
    d = _drivers(netlist)
    outs = list(netlist["outputs"] if outs is None else outs)
    top = _xor2(d, _skip(d, outs[-1]))
    for k in range(len(outs) - 1):
        found = _adder_at(d, outs[k:])
        if found is not None:
            found["offset"] = k
            yield found
        for c in (top or ()) + (outs[-1],):
            found = _adder_at(d, outs[k:-1], c)
            if found is not None:
                found["offset"] = k
                yield found


def find_final_adder(netlist, outs=None):
    """The first of ``final_adder_candidates``, or None."""
    return next(final_adder_candidates(netlist, outs), None)


def _rca(n, cin, cout):
    """``Netlist.Arith.rca``, numbered: (base, gates, ffD, outs, names)."""
    gates = [] if cin else [("zero", [])]
    for i in range(n):
        o = 2 * n + 1 + 5 * i
        c = 2 * n if i == 0 else 2 * n + 5 * i
        gates += [("xor", [i, n + i]), ("xor", [o, c]), ("and", [i, n + i]), ("and", [o, c]),
                  ("or", [o + 2, o + 3])]
    outs = [2 * n + 2 + 5 * i for i in range(n)] + ([7 * n] if cout else [])
    return 2 * n + (1 if cin else 0), gates, [], outs, None


def final_adder_step(netlist, found=None, *, cin=None, cout=None, scale=None, solver=None):
    """An adder step for a ``logic-arithmetic`` certificate: the gates ``found["cone"]``
    between the words ``a``, ``b`` and the sum ``s`` add (``found`` from ``find_final_adder``
    by default). ``scale`` (default ``2^offset``, the weight of the sum's first bit in the
    formula) is the multiple of the relation used. Builds the copy of the cone and the
    ripple-carry adder exactly as Englib does, and asks the SAT solver for an LRAT proof that
    they agree. Raises ``ValueError`` if they do not."""
    found = found or find_final_adder(netlist)
    if found is None:
        raise ValueError("no final adder found")
    cout = found.get("cout") if cout is None else cout
    base, gates, _, _, names = _number(netlist)
    num = {x: i for i, x in enumerate(names)}
    a, b, s = found["a"], found["b"], found["s"]
    n = len(s)
    leaves = [num[x] for x in a + b + ([cin] if cin else [])]
    cone = sorted(num[x] - base for x in found["cone"])
    where = leaves + [base + k for k in cone]
    first = {}
    for j, x in enumerate(where):
        first.setdefault(x, j)
    idx = lambda x: first.get(x, len(where))
    left = (len(leaves), [(gates[k][0], [idx(x) for x in gates[k][1]]) for k in cone], [],
            [idx(num[x]) for x in s + ([cout] if cout else [])], None)
    clauses, nvars, _ = miter_numbered(left, _rca(n, cin is not None, cout is not None))
    verdict, proof = _solve(clauses, nvars, solver or find_cadical())
    if verdict != "unsat":
        raise ValueError("the cone is not an adder of its words (the SAT solver found a "
                         "difference with a ripple-carry adder)")
    step = {"a": a, "b": b, "s": s, "cone": found["cone"], "proof": proof}
    if cin:
        step["cin"] = cin
    if cout:
        step["cout"] = cout
    scale = 2 ** found.get("offset", 0) if scale is None else scale
    if scale != 1:
        step["scale"] = scale
    return {"adder": step}


def _with_final_adder(netlist):
    """The final adder step (the first candidate that the SAT solver proves), then the steps
    of ``adder_steps`` outside its cone."""
    step = None
    for found in final_adder_candidates(netlist):
        try:
            step = final_adder_step(netlist, found)
            break
        except ValueError:
            continue
    if step is None:
        raise ValueError("no final adder found among the outputs")
    d = _drivers(netlist)
    cone = {x for x in found["cone"] if d[x]["type"] not in ("zero", "one")}
    steps = [step]
    for st in adder_steps(netlist):
        if st["net"] in cone:
            continue
        if "rule" in st and cone.intersection(st["rule"]["cone"]):
            continue
        steps.append(st)
    return steps

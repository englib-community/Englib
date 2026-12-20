"""``integer-ranges`` and ``integer-cases`` certificates: no overflow in an integer computation
or loop, for every input within its range; no gap and no overlap in a table of integer cases.

A computation is given as in the certificates: ``variables`` (each with a ``type`` such as
``"int16"``, or ``low`` and ``high``, or the ``values`` of an enumeration; a state variable also
has ``next``, the node giving its value at the next pass, and optionally ``initial``) and
``nodes`` (each with a ``name``, an ``op`` and ``args``, and optionally a ``type`` or ``low`` and
``high`` it must stay within). ``integer_ranges_certificate`` evaluates intervals and adds a tree
of splits where they are too wide; a real overflow raises ``Overflow`` with the values that
cause it.

A table of cases is given as ``variables`` and ``cases`` (each with a ``name`` and conditions
``when``: ``variable``, ``low`` and/or ``high``). ``integer_cases_certificate`` adds the tree of
splits; a gap raises ``CaseGap`` and an overlap ``CaseOverlap``, each with a point.

With ``strict=False`` nothing is raised: the certificate holds what was found, and the checker
refuses it. Nothing here is trusted: the certificate is checked.
"""

from __future__ import annotations

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "CaseGap",
    "CaseOverlap",
    "Overflow",
    "RangeUnproved",
    "integer_cases_certificate",
    "integer_ranges_certificate",
    "integer_type_range",
]


class Overflow(Exception):
    """With the ``values`` of the variables, ``node`` leaves its range: a real overflow (or, for
    the next value of a state variable, a range that is not an invariant)."""

    def __init__(self, node, values, message):
        super().__init__(message)
        self.node, self.values = node, values


class RangeUnproved(Exception):
    """No overflow found, but the intervals stay too wide after ``max_pieces`` pieces."""


class CaseGap(Exception):
    """No case applies at ``values``."""

    def __init__(self, values, message):
        super().__init__(message)
        self.values = values


class CaseOverlap(Exception):
    """The ``cases`` both apply at ``values``."""

    def __init__(self, cases, values, message):
        super().__init__(message)
        self.cases, self.values = cases, values


def integer_type_range(t: str) -> tuple[int, int]:
    """The range of ``intN`` (two's complement) or ``uintN``."""
    if t.startswith("uint"):
        n = int(t[4:])
        return 0, 2 ** n - 1
    if t.startswith("int"):
        n = int(t[3:])
        return -(2 ** (n - 1)), 2 ** (n - 1) - 1
    raise ValueError(f"{t!r} is not intN or uintN")


def _range(d: dict):
    r = None
    if "values" in d:
        return 0, len(d["values"]) - 1
    if "type" in d:
        r = integer_type_range(d["type"])
    if "low" in d or "high" in d:
        lo, hi = d.get("low"), d.get("high")
        if r is None:
            return lo, hi
        return max(r[0], lo if lo is not None else r[0]), min(r[1], hi if hi is not None else r[1])
    return r


def _code(var: dict, value):
    return var["values"].index(value) if isinstance(value, str) else int(value)


def _show(var: dict, k: int):
    return var["values"][k] if "values" in var and 0 <= k < len(var["values"]) else k


def _text(variables, point):
    return ", ".join(f"{v['name']} = {_show(v, point[x])}" for x, v in enumerate(variables))


def _tdiv(a: int, k: int) -> int:
    q = abs(a) // k
    return q if a >= 0 else -q


class _Prog:
    """The computation with names turned into numbers, in the checker's order."""

    def __init__(self, variables, nodes):
        self.vars = variables
        self.vidx = {v["name"]: x for x, v in enumerate(variables)}
        self.range = [_range(v) for v in variables]
        self.ops = [("var", x) for x in range(len(variables))]
        self.bound = [None] * len(variables)
        self.label = [f"variable {v['name']}" for v in variables]
        place = {}
        for n in nodes:
            op, args = n["op"], n.get("args", [])

            def ref(a):
                if isinstance(a, str):
                    return self.vidx[a] if a in self.vidx else place[a]
                self.ops.append(("const", int(a)))
                self.bound.append(None)
                self.label.append(f"a constant of node {n['name']}")
                return len(self.ops) - 1

            if op == "const":
                o = ("const", n["value"])
            elif op in ("add", "sub", "mul", "min", "max"):
                o = (op, ref(args[0]), ref(args[1]))
            elif op in ("neg", "abs"):
                o = (op, ref(args[0]))
            elif op in ("div", "rem", "shl", "shr"):
                o = (op, ref(args[0]), int(args[1]))
            elif op == "clamp":
                o = (op, ref(args[0]), int(args[1]), int(args[2]))
            else:
                raise ValueError(f"node {n['name']}: {op!r} is not an operation")
            place[n["name"]] = len(self.ops)
            self.ops.append(o)
            self.bound.append(_range(n))
            self.label.append(f"node {n['name']}")
        self.next = [(x, place[v["next"]]) for x, v in enumerate(variables) if "next" in v]
        self.deps = []
        for o in self.ops:
            if o[0] == "var":
                self.deps.append({o[1]})
            elif o[0] == "const":
                self.deps.append(set())
            elif o[0] in ("add", "sub", "mul", "min", "max"):
                self.deps.append(self.deps[o[1]] | self.deps[o[2]])
            else:
                self.deps.append(self.deps[o[1]])

    def values(self, point):
        val = []
        for o in self.ops:
            t = o[0]
            if t == "var":
                r = point[o[1]]
            elif t == "const":
                r = o[1]
            elif t == "add":
                r = val[o[1]] + val[o[2]]
            elif t == "sub":
                r = val[o[1]] - val[o[2]]
            elif t == "mul":
                r = val[o[1]] * val[o[2]]
            elif t == "min":
                r = min(val[o[1]], val[o[2]])
            elif t == "max":
                r = max(val[o[1]], val[o[2]])
            elif t == "neg":
                r = -val[o[1]]
            elif t == "abs":
                r = abs(val[o[1]])
            elif t == "div":
                r = _tdiv(val[o[1]], o[2])
            elif t == "rem":
                r = val[o[1]] - o[2] * _tdiv(val[o[1]], o[2])
            elif t == "shl":
                r = val[o[1]] << o[2]
            elif t == "shr":
                r = val[o[1]] >> o[2]
            else:
                r = max(o[2], min(val[o[1]], o[3]))
            val.append(r)
        return val

    def intervals(self, cell):
        iv = []
        for o in self.ops:
            t = o[0]
            p = iv[o[1]] if t not in ("var", "const") else None
            q = iv[o[2]] if t in ("add", "sub", "mul", "min", "max") else None
            if t == "var":
                r = cell[o[1]]
            elif t == "const":
                r = (o[1], o[1])
            elif t == "add":
                r = (p[0] + q[0], p[1] + q[1])
            elif t == "sub":
                r = (p[0] - q[1], p[1] - q[0])
            elif t == "mul":
                c = (p[0] * q[0], p[0] * q[1], p[1] * q[0], p[1] * q[1])
                r = (min(c), max(c))
            elif t == "min":
                r = (min(p[0], q[0]), min(p[1], q[1]))
            elif t == "max":
                r = (max(p[0], q[0]), max(p[1], q[1]))
            elif t == "neg":
                r = (-p[1], -p[0])
            elif t == "abs":
                r = p if p[0] >= 0 else (-p[1], -p[0]) if p[1] <= 0 else (0, max(-p[0], p[1]))
            elif t == "div":
                r = (_tdiv(p[0], o[2]), _tdiv(p[1], o[2]))
            elif t == "rem":
                k = o[2]
                if _tdiv(p[0], k) == _tdiv(p[1], k):
                    r = (p[0] - k * _tdiv(p[0], k), p[1] - k * _tdiv(p[1], k))
                else:
                    r = (0 if p[0] >= 0 else max(p[0], 1 - k),
                         0 if p[1] <= 0 else min(p[1], k - 1))
            elif t == "shl":
                r = (p[0] << o[2], p[1] << o[2])
            elif t == "shr":
                r = (p[0] >> o[2], p[1] >> o[2])
            else:
                r = (max(o[2], min(p[0], o[3])), max(o[2], min(p[1], o[3])))
            iv.append(r)
        return iv

    def failure(self, iv_or_val, exact=False, skip=()):
        """The first declared range broken: (label, value or interval, range, node), or None."""
        def out(p, q):
            return p[0] < q[0] or p[1] > q[1]
        for i, b in enumerate(self.bound):
            if b is not None and i not in skip:
                p = (iv_or_val[i], iv_or_val[i]) if exact else iv_or_val[i]
                if out(p, b):
                    return self.label[i], p, b, i
        for x, i in self.next:
            if ("next", i) in skip:
                continue
            p = (iv_or_val[i], iv_or_val[i]) if exact else iv_or_val[i]
            if out(p, self.range[x]):
                return f"the next value of {self.vars[x]['name']} ({self.label[i]})", p, \
                    self.range[x], ("next", i)
        return None


def integer_ranges_certificate(variables: list, nodes: list, max_pieces: int = 10_000,
                               strict: bool = True, name: str | None = None) -> dict:
    """An ``integer-ranges`` certificate, with a tree of splits where intervals are too wide.
    Raises ``Overflow`` with values that overflow, or ``RangeUnproved`` past ``max_pieces``."""
    P = _Prog(variables, nodes)
    pieces = [0]
    # checks that really fail (strict=False): the tree is built for the others
    skip: set = set()

    def probe(cell):
        for point in (tuple(lo for lo, _ in cell), tuple(hi for _, hi in cell),
                      tuple((lo + hi) // 2 for lo, hi in cell)):
            f = P.failure(P.values(point), exact=True, skip=skip)
            if f:
                return point, f
        return None

    def build(cell):
        f = P.failure(P.intervals(cell), skip=skip)
        if f is None:
            pieces[0] += 1
            return "leaf"
        found = probe(cell)
        if found and not strict:
            skip.add(found[1][3])
            return build(cell)
        if found or all(lo == hi for lo, hi in cell) or pieces[0] >= max_pieces:
            if strict:
                if found:
                    point, (label, p, b, _) = found
                    raise Overflow(label, point, f"{label} = {p[0]}, outside {b[0]}..{b[1]}, "
                                   f"with {_text(variables, point)}")
                raise RangeUnproved(f"{f[0]} may reach {f[1][0]}..{f[1][1]}, outside "
                                    f"{f[2][0]}..{f[2][1]}, after {pieces[0]} pieces")
            pieces[0] += 1
            return "leaf"
        # halve the widest variable that the failing node depends on
        node = f[3][1] if isinstance(f[3], tuple) else f[3]
        dep = [y for y in P.deps[node] if cell[y][1] > cell[y][0]] or \
            [y for y in range(len(cell)) if cell[y][1] > cell[y][0]]
        x = max(dep, key=lambda y: cell[y][1] - cell[y][0])
        lo, hi = cell[x]
        c = (lo + hi) // 2
        le, gt = list(cell), list(cell)
        le[x], gt[x] = (lo, c), (c + 1, hi)
        return {"split": variables[x]["name"], "at": _show(variables[x], c),
                "le": build(le), "gt": build(gt)}

    tree = build(list(P.range))
    cert = {"kind": "integer-ranges", "variables": variables, "nodes": nodes}
    if tree != "leaf":
        cert["split"] = tree
    if name:
        cert["name"] = name
    return cert


def integer_cases_certificate(variables: list, cases: list, strict: bool = True,
                              name: str | None = None) -> dict:
    """An ``integer-cases`` certificate, with a tree of splits along the ends of the cases.
    Raises ``CaseGap`` or ``CaseOverlap`` with a point."""
    vidx = {v["name"]: x for x, v in enumerate(variables)}
    rng = [_range(v) for v in variables]
    boxes = []
    for c in cases:
        box = list(rng)
        for d in c.get("when", []):
            x = vidx[d["variable"]]
            lo, hi = box[x]
            if "low" in d:
                lo = max(lo, _code(variables[x], d["low"]))
            if "high" in d:
                hi = min(hi, _code(variables[x], d["high"]))
            box[x] = (lo, hi)
        boxes.append(box)

    def meet(k, cell):
        return [(max(a[0], b[0]), min(a[1], b[1])) for a, b in zip(boxes[k], cell)]

    def nonempty(cell):
        return all(lo <= hi for lo, hi in cell)

    def cname(k):
        return f"{k} ({cases[k]['name']})" if cases[k].get("name") else str(k)

    def build(cell, cand):
        ms = [k for k in cand if nonempty(meet(k, cell))]
        if not ms:
            point = [lo for lo, _ in cell]
            if strict:
                raise CaseGap(point, f"no case applies at {_text(variables, point)}")
            return "leaf"
        if len(ms) == 1 and meet(ms[0], cell) == list(cell):
            return "leaf"
        for i in range(len(ms)):
            for j in range(i):
                both = [(max(a[0], b[0]), min(a[1], b[1]))
                        for a, b in zip(meet(ms[i], cell), meet(ms[j], cell))]
                if nonempty(both) and strict:
                    point = [lo for lo, _ in both]
                    raise CaseOverlap((ms[j], ms[i]), point, f"cases {cname(ms[j])} and "
                                      f"{cname(ms[i])} both apply at {_text(variables, point)}")
        # cut where a case meeting the piece ends inside it
        cuts: dict = {}
        for k in ms:
            for x, ((a, b), (lo, hi)) in enumerate(zip(boxes[k], cell)):
                for c in (a - 1, b):
                    if lo <= c < hi:
                        cuts.setdefault(x, set()).add(c)
        if not cuts:
            return "leaf"  # (strict=False) cases that overlap on the whole piece
        x = max(cuts, key=lambda y: len(cuts[y]))
        cs = sorted(cuts[x])
        c = cs[len(cs) // 2]
        le, gt = list(cell), list(cell)
        le[x], gt[x] = (cell[x][0], c), (c + 1, cell[x][1])
        return {"split": variables[x]["name"], "at": _show(variables[x], c),
                "le": build(le, ms), "gt": build(gt, ms)}

    tree = build(list(rng), list(range(len(cases))))
    cert = {"kind": "integer-cases", "variables": variables, "cases": cases}
    if tree != "leaf":
        cert["split"] = tree
    if name:
        cert["name"] = name
    return cert

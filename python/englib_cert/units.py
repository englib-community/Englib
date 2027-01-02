"""``unit-consistency`` certificates: the equations of a program have consistent dimensions and
the coefficients their units require.

Quantities are numbers in units (``{"name": "v", "unit": "km/h"}``); an equation is ``lhs = Σ
terms``, each term ``coefficient · π^pi · Π quantity^power``, optionally standing for a physical
``constant``. ``unit_factor`` gives the exact coefficient converting one unit into another, as a
``(Fraction, power of π)``; ``unit_consistency_certificate`` assembles a certificate and, with
``strict``, raises ``UnitMismatch`` at the first term whose dimension or coefficient is wrong.

The units are those of the SI Brochure (BIPM, 9th edition, version 4.01, Tables 2, 4, 7 and 8;
see ``Englib.Core.UnitCheck.Defs``), the ones a certificate declares, and further base units.
Nothing here is trusted: the certificate is checked.
"""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text, read_fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "UnitMismatch",
    "rat",
    "unit_consistency_certificate",
    "unit_conversion",
    "unit_factor",
]


class UnitMismatch(Exception):
    """A term's dimension differs from its left side's, or its coefficient from the one the units
    require (``required``, a ``(Fraction, power of π)``)."""

    def __init__(self, message, required=None):
        super().__init__(message)
        self.required = required


def _d(s=0, m=0, kg=0, a=0, k=0, mol=0, cd=0):
    return (s, m, kg, a, k, mol, cd)


_BASES = ["s", "m", "kg", "A", "K", "mol", "cd"]
# the same tables as Englib/Core/UnitCheck/Defs.lean
_SI = {
    "s": _d(s=1), "m": _d(m=1), "kg": _d(kg=1), "A": _d(a=1), "K": _d(k=1), "mol": _d(mol=1),
    "cd": _d(cd=1), "rad": _d(), "sr": _d(), "Hz": _d(s=-1), "N": _d(-2, 1, 1),
    "Pa": _d(-2, -1, 1), "J": _d(-2, 2, 1), "W": _d(-3, 2, 1), "C": _d(1, 0, 0, 1),
    "V": _d(-3, 2, 1, -1), "F": _d(4, -2, -1, 2), "Ω": _d(-3, 2, 1, -2), "S": _d(3, -2, -1, 2),
    "Wb": _d(-2, 2, 1, -1), "T": _d(-2, 0, 1, -1), "H": _d(-2, 2, 1, -2), "lm": _d(cd=1),
    "lx": _d(0, -2, 0, 0, 0, 0, 1), "Bq": _d(s=-1), "Gy": _d(-2, 2), "Sv": _d(-2, 2),
    "kat": _d(s=-1, mol=1),
}
_OTHER = {
    "min": ((Fraction(60), 0), _d(s=1)), "h": ((Fraction(3600), 0), _d(s=1)),
    "d": ((Fraction(86400), 0), _d(s=1)), "°": ((Fraction(1, 180), 1), _d()),
    "′": ((Fraction(1, 10800), 1), _d()), "″": ((Fraction(1, 648000), 1), _d()),
    "a": ((Fraction(100), 0), _d(m=2)), "ha": ((Fraction(10000), 0), _d(m=2)),
    "b": ((Fraction(1, 10 ** 28), 0), _d(m=2)), "l": ((Fraction(1, 1000), 0), _d(m=3)),
    "L": ((Fraction(1, 1000), 0), _d(m=3)), "t": ((Fraction(1000), 0), _d(kg=1)),
    "Å": ((Fraction(1, 10 ** 10), 0), _d(m=1)), "Gal": ((Fraction(1, 100), 0), _d(-2, 1)),
    "bar": ((Fraction(100000), 0), _d(-2, -1, 1)),
    "au": ((Fraction(149597870700), 0), _d(m=1)),
    "eV": ((Fraction(1602176634, 10 ** 28), 0), _d(-2, 2, 1)),
    "var": ((Fraction(1), 0), _d(-3, 2, 1)),
}
_LBF = Fraction(44482216152605, 10 ** 13)
_INCH = Fraction(127, 5000)
# US customary and sea units (NIST SP 811, Appendix B)
_CUSTOMARY = {
    name: ((Fraction(size), 0), dim) for name, size, dim in [
        ("in", _INCH, _d(m=1)), ("ft", Fraction(381, 1250), _d(m=1)),
        ("yd", Fraction(1143, 1250), _d(m=1)), ("mi", Fraction(201168, 125), _d(m=1)),
        ("nmi", 1852, _d(m=1)), ("knot", Fraction(463, 900), _d(-1, 1)),
        ("lb", Fraction(45359237, 10 ** 8), _d(kg=1)),
        ("oz", Fraction(45359237, 16 * 10 ** 8), _d(kg=1)), ("lbf", _LBF, _d(-2, 1, 1)),
        ("psi", _LBF / _INCH ** 2, _d(-2, -1, 1)),
        ("hp", 550 * Fraction(381, 1250) * _LBF, _d(-3, 2, 1)),
        ("galUS", 231 * _INCH ** 3, _d(m=3)), ("°R", Fraction(5, 9), _d(k=1)),
        ("degR", Fraction(5, 9), _d(k=1))]}
# scales that do not start at zero: size of a degree in K, and the K at 0 degrees
_AFFINE = {
    "°C": (Fraction(1), Fraction(5463, 20)), "degC": (Fraction(1), Fraction(5463, 20)),
    "°F": (Fraction(5, 9), Fraction(45967, 180)), "degF": (Fraction(5, 9), Fraction(45967, 180))}
_PREFIX = {"Q": 30, "R": 27, "Y": 24, "Z": 21, "E": 18, "P": 15, "T": 12, "G": 9, "M": 6,
           "k": 3, "h": 2, "da": 1, "d": -1, "c": -2, "m": -3, "µ": -6, "μ": -6, "n": -9,
           "p": -12, "f": -15, "a": -18, "z": -21, "y": -24, "r": -27, "q": -30}
_SUP = {c: i for i, c in enumerate("⁰¹²³⁴⁵⁶⁷⁸⁹")}
_STOP = set(" ·*./()^-−⁻0123456789") | set(_SUP)


def _lookup(sym):
    if sym in _SI:
        return (Fraction(1), 0), _SI[sym]
    if sym in _OTHER:
        return _OTHER[sym]
    if sym in _CUSTOMARY:
        return _CUSTOMARY[sym]
    found = []
    for p, n in _PREFIX.items():
        if sym.startswith(p) and len(sym) > len(p):
            rest = sym[len(p):]
            if rest == "g":
                found.append(((Fraction(10) ** n / 1000, 0), _d(kg=1)))
            elif rest != "kg" and rest in _SI:
                found.append(((Fraction(10) ** n, 0), _SI[rest]))
    if len(found) == 1:
        return found[0]
    if sym == "g":
        return (Fraction(1, 1000), 0), _d(kg=1)
    return None


def _mul(a, b):
    (sa, da), (sb, db) = a, b
    n = max(len(da), len(db))
    da, db = tuple(da) + (0,) * (n - len(da)), tuple(db) + (0,) * (n - len(db))
    return (sa[0] * sb[0], sa[1] + sb[1]), tuple(x + y for x, y in zip(da, db))


def _pow(a, p):
    (s, d) = a
    return (s[0] ** p, s[1] * p), tuple(p * x for x in d)


class _Units:
    def __init__(self, bases=(), units=()):
        self.names = _BASES + list(bases)
        self.declared = {}
        for j, b in enumerate(bases):
            self.declared[b] = ((Fraction(1), 0), (0,) * (7 + j) + (1,))
        self.affine = {name: (((size, 0), _d(k=1)), zero)
                       for name, (size, zero) in _AFFINE.items()}
        for u in units:
            v = read_fraction(u["value"])
            base = self.parse(u["unit"])
            size = _mul(((v, u.get("pi", 0)), ()), base)
            zero = read_fraction(u.get("offset", 0)) * base[0][0]
            name = u["symbol"]
            known = self.affine.get(name) or (
                (_CUSTOMARY[name], 0) if name in _CUSTOMARY else None)
            if known is not None:
                if known != (size, zero):
                    raise ValueError(f"{name!r} is in the catalogue with another value")
            elif zero:
                self.affine[name] = (size, zero)
            else:
                self.declared[name] = size

    def quantity(self, text):
        """The unit of a quantity and where its zero is, in SI."""
        return self.affine[text] if text in self.affine else (self.parse(text), Fraction(0))

    def look(self, sym):
        u = self.declared.get(sym) or _lookup(sym)
        if u is None:
            if sym in self.affine:
                raise UnitMismatch(f"{sym!r} does not start at zero: use it as a whole unit in a "
                                   "conversion, and write a difference of temperatures in K")
            raise ValueError(f"{sym!r} is not a unit")
        return u

    def parse(self, text):
        cs, i = text, [0]

        def peek():
            return cs[i[0]] if i[0] < len(cs) else None

        def exponent():
            if peek() == "^":
                i[0] += 1
            neg = peek() in ("-", "−", "⁻")
            if neg:
                i[0] += 1
            digits = ""
            while peek() is not None and (peek().isdigit() or peek() in _SUP):
                c = peek()
                digits += str(_SUP[c]) if c in _SUP else c
                i[0] += 1
            return (-int(digits) if neg else int(digits)) if digits else 1

        def factor():
            if peek() == "(":
                i[0] += 1
                u = expr()
                if peek() != ")":
                    raise ValueError(f"a ')' is missing in {text!r}")
                i[0] += 1
                return _pow(u, exponent())
            if peek() == "1":
                i[0] += 1
                return ((Fraction(1), 0), ())
            j = i[0]
            while peek() is not None and peek() not in _STOP:
                i[0] += 1
            if i[0] == j:
                raise ValueError(f"unexpected {peek()!r} in {text!r}")
            return _pow(self.look(cs[j:i[0]]), exponent())

        def product():
            acc = ((Fraction(1), 0), ())
            while peek() is not None and peek() not in "/)":
                if peek() in " ·*.":
                    i[0] += 1
                    continue
                acc = _mul(acc, factor())
            return acc

        def expr():
            num = product()
            if peek() == "/":
                i[0] += 1
                num = _mul(num, _pow(product(), -1))
            return num

        u = expr()
        if i[0] != len(cs):
            raise ValueError(f"unexpected {cs[i[0]:]!r} in {text!r}")
        return u


def unit_factor(from_unit: str, to_unit: str, bases=(), units=()):
    """The coefficient converting a number in ``from_unit`` into ``to_unit``, as ``(Fraction,
    power of π)``: ``unit_factor("m/s", "km/h") == (Fraction(18, 5), 0)``."""
    U = _Units(bases, units)
    (sa, da), (sb, db) = U.parse(from_unit), U.parse(to_unit)
    n = max(len(da), len(db))
    if tuple(da) + (0,) * (n - len(da)) != tuple(db) + (0,) * (n - len(db)):
        raise UnitMismatch(f"{from_unit} and {to_unit} have different dimensions")
    return sa[0] / sb[0], sa[1] - sb[1]


def unit_conversion(from_unit: str, to_unit: str, units=()):
    """``(coefficient, power of π, offset)`` with ``to = coefficient · π^power · from + offset``,
    for scales that may not start at zero: ``unit_conversion("°C", "°F")`` is ``(Fraction(9, 5),
    0, Fraction(32))``."""
    U = _Units((), units)
    ((sa, da), za), ((sb, db), zb) = U.quantity(from_unit), U.quantity(to_unit)
    n = max(len(da), len(db))
    if tuple(da) + (0,) * (n - len(da)) != tuple(db) + (0,) * (n - len(db)):
        raise UnitMismatch(f"{from_unit} and {to_unit} have different dimensions")
    if za != zb and sb[1]:
        raise UnitMismatch(f"a constant needs a unit of rational size, not {to_unit}")
    return sa[0] / sb[0], sa[1] - sb[1], (za - zb) / sb[0]


def rat(x) -> dict:
    """An exact fraction as the certificates write it (``fraction_text``)."""
    f = Fraction(x)
    return fraction_text(f)


def _dims_text(names, d):
    parts = [names[i] if e == 1 else f"{names[i]}{e}" for i, e in enumerate(d) if e]
    return " ".join(parts) or "1"


def unit_consistency_certificate(quantities: list, equations: list, units=(), bases=(),
                                 strict: bool = True, name: str | None = None,
                                 conversions=()) -> dict:
    """A ``unit-consistency`` certificate; with ``strict``, raises ``UnitMismatch`` at the first
    wrong term.

    ``conversions``: ``{"from": quantity, "to": quantity, "coefficient": c, "offset": d}`` for
    code that computes ``to = c · from + d``, as between °C and K; a quantity in a unit that does
    not start at zero (``°C``, ``°F``, or one declared with ``offset``) may only appear there."""
    U = _Units(bases, units)
    full = {q["name"]: U.quantity(q["unit"]) for q in quantities}
    qs = {n: u for n, (u, _) in full.items()}
    zeros = {n: z for n, (_, z) in full.items() if z}
    if strict:
        for i, e in enumerate(equations):
            label = f"equations[{i}]" + (f" ({e['name']})" if e.get("name") else "")
            for n in [e["lhs"]] + [f["quantity"] for t in e["terms"]
                                   for f in t.get("factors", [])]:
                if n in zeros:
                    raise UnitMismatch(f"{label}: {n} is on a scale that does not start at zero: "
                                       "convert it first, with a conversion")
            ls = qs[e["lhs"]]
            for k, t in enumerate(e["terms"]):
                acc = ((Fraction(1), 0), ())
                c = t.get("constant")
                if c:
                    v = read_fraction(c["value"])
                    acc = _mul(((v, c.get("pi", 0)), ()), U.parse(c.get("unit", "1")))
                for f in t.get("factors", []):
                    acc = _mul(acc, _pow(qs[f["quantity"]], f.get("power", 1)))
                (s, d) = _mul(acc, _pow(ls, -1))
                if any(d):
                    raise UnitMismatch(f"{label}, term {k}: its dimension differs from the "
                                       f"left side's by {_dims_text(U.names, d)}")
                coef = (read_fraction(t["coefficient"]),
                        t.get("pi", 0))
                tol = t.get("tolerance")
                if tol is None and coef != s:
                    raise UnitMismatch(f"{label}, term {k}: the coefficient is {coef[0]}"
                                       f"{'·π^%d' % coef[1] if coef[1] else ''}, the units "
                                       f"require {s[0]}{'·π^%d' % s[1] if s[1] else ''}", s)
    if strict:
        for i, c in enumerate(conversions):
            (sa, da), za = full[c["from"]]
            (sb, db), zb = full[c["to"]]
            if any(_mul((sa, da), _pow((sb, db), -1))[1]):
                raise UnitMismatch(f"conversions[{i}]: not the same dimension")
            want = (sa[0] / sb[0], sa[1] - sb[1])
            shift = (za - zb) / sb[0]
            got = (read_fraction(c["coefficient"]), c.get("pi", 0))
            offset = read_fraction(c.get("offset", 0))
            if c.get("tolerance") is None and (got, offset) != (want, shift):
                raise UnitMismatch(f"conversions[{i}]: the units require to = {want[0]} · from "
                                   f"+ {shift}", want)
    cert = {"kind": "unit-consistency"}
    if bases:
        cert["bases"] = list(bases)
    if units:
        cert["units"] = list(units)
    cert["quantities"] = quantities
    cert["equations"] = equations
    if conversions:
        cert["conversions"] = list(conversions)
    if name:
        cert["name"] = name
    return cert

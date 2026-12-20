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

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "UnitMismatch",
    "rat",
    "unit_consistency_certificate",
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
        for u in units:
            v = Fraction(u["value"]["num"], u["value"]["den"])
            self.declared[u["symbol"]] = _mul(((v, u.get("pi", 0)), ()), self.parse(u["unit"]))

    def look(self, sym):
        u = self.declared.get(sym) or _lookup(sym)
        if u is None:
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


def rat(x) -> dict:
    """An exact fraction as the certificates write it: ``{"num": …, "den": …}``."""
    f = Fraction(x)
    return {"num": f.numerator, "den": f.denominator}


def _dims_text(names, d):
    parts = [names[i] if e == 1 else f"{names[i]}{e}" for i, e in enumerate(d) if e]
    return " ".join(parts) or "1"


def unit_consistency_certificate(quantities: list, equations: list, units=(), bases=(),
                                 strict: bool = True, name: str | None = None) -> dict:
    """A ``unit-consistency`` certificate; with ``strict``, raises ``UnitMismatch`` at the first
    wrong term."""
    U = _Units(bases, units)
    qs = {q["name"]: U.parse(q["unit"]) for q in quantities}
    if strict:
        for i, e in enumerate(equations):
            label = f"equations[{i}]" + (f" ({e['name']})" if e.get("name") else "")
            ls = qs[e["lhs"]]
            for k, t in enumerate(e["terms"]):
                acc = ((Fraction(1), 0), ())
                c = t.get("constant")
                if c:
                    v = Fraction(c["value"]["num"], c["value"]["den"])
                    acc = _mul(((v, c.get("pi", 0)), ()), U.parse(c.get("unit", "1")))
                for f in t.get("factors", []):
                    acc = _mul(acc, _pow(qs[f["quantity"]], f.get("power", 1)))
                (s, d) = _mul(acc, _pow(ls, -1))
                if any(d):
                    raise UnitMismatch(f"{label}, term {k}: its dimension differs from the "
                                       f"left side's by {_dims_text(U.names, d)}")
                coef = (Fraction(t["coefficient"]["num"], t["coefficient"]["den"]),
                        t.get("pi", 0))
                tol = t.get("tolerance")
                if tol is None and coef != s:
                    raise UnitMismatch(f"{label}, term {k}: the coefficient is {coef[0]}"
                                       f"{'·π^%d' % coef[1] if coef[1] else ''}, the units "
                                       f"require {s[0]}{'·π^%d' % s[1] if s[1] else ''}", s)
    cert = {"kind": "unit-consistency"}
    if bases:
        cert["bases"] = list(bases)
    if units:
        cert["units"] = list(units)
    cert["quantities"] = quantities
    cert["equations"] = equations
    if name:
        cert["name"] = name
    return cert

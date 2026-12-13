"""SPICE netlists of linear circuits, read into ``circuit`` certificates.

Supported parts: resistors (``R``), inductors (``L``), capacitors (``C``), independent voltage
sources (``V``) and current sources (``I``). Diodes, transistors, sub-circuits, controlled
sources and ``.param`` are refused, with a message.

The ``circuit`` check needs a positive resistance in every branch. A real inductor, capacitor or
voltage source has some; give it with the LTspice keyword ``Rser=`` (for example
``L1 a b 10m Rser=0.2``). A part that needs it and has none is refused.

Analyses:

* ``"dc"``: inductors are shorts (their ``Rser`` stays), capacitors are open (left out), sources
  take their ``DC`` value;
* ``("ac", f)``: one frequency ``f`` in Hz; sources take their ``AC`` magnitude and phase. The
  reactances ``2 pi f L`` and ``-1 / (2 pi f C)`` are rounded to fractions (pi to
  ``PI_DIGITS`` digits); the proof is about the circuit with those reactances.

Numbers keep SPICE suffixes (``f p n u m k meg g t``, and ``mil``), read exactly.
"""

from __future__ import annotations

import math
import re
from fractions import Fraction
from pathlib import Path

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "spice_circuit_certificate",
    "spice_parse",
]

PI_DIGITS = 15
_SUFFIX = [("meg", Fraction(10) ** 6), ("mil", Fraction(254, 10 ** 7)),
           ("f", Fraction(1, 10 ** 15)), ("p", Fraction(1, 10 ** 12)), ("n", Fraction(1, 10 ** 9)), ("u", Fraction(1, 10 ** 6)),
           ("m", Fraction(1, 10 ** 3)), ("k", Fraction(10 ** 3)), ("g", Fraction(10 ** 9)),
           ("t", Fraction(10 ** 12))]


def spice_number(text: str) -> Fraction:
    """A SPICE number, exactly: ``4.7k`` is 4700, ``10meg`` is 10 000 000, ``1e-3`` is 1/1000.
    Letters after the suffix (units such as ``ohm`` or ``F``) are ignored, as in SPICE."""
    m = re.fullmatch(r"([+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?)([a-z]*)", text.strip().lower())
    if not m:
        raise ValueError(f"not a number: {text!r}")
    value = Fraction(m.group(1))
    rest = m.group(2)
    for suf, scale in _SUFFIX:
        if rest.startswith(suf):
            return value * scale
    return value


def _lines(text: str):
    """The netlist lines, with continuations joined and comments removed. The first line of a
    SPICE file is its title."""
    out = []
    for raw in text.splitlines()[1:]:
        line = raw.split(";")[0].rstrip()
        if not line.strip() or line.lstrip().startswith("*"):
            continue
        if line.startswith("+") and out:
            out[-1] += " " + line[1:]
        else:
            out.append(line.strip())
    return out


def spice_parse(text: str) -> list[dict]:
    """The parts of a SPICE netlist: dicts with ``name``, ``type`` (``R L C V I``), ``n1``,
    ``n2``, ``value``, ``rser`` (or None), ``dc``, ``ac`` and ``phase``."""
    parts = []
    for line in _lines(text):
        low = line.lower()
        if low.startswith(".end"):
            break
        if low.startswith("."):
            cmd = low.split()[0]
            if cmd in (".op", ".ac", ".tran", ".dc", ".title", ".options", ".option"):
                continue
            raise ValueError(f"{cmd}: not supported (only linear parts, without parameters)")
        tok = line.split()
        name, kind = tok[0], tok[0][0].upper()
        if kind not in "RLCVI":
            raise ValueError(f"{name}: parts of type {kind} are not supported (only R, L, C, V "
                             "and I: the circuit check is for linear circuits)")
        if len(tok) < 3:
            raise ValueError(f"{name}: needs two nodes")
        p = {"name": name, "type": kind, "n1": tok[1], "n2": tok[2], "value": None,
             "rser": None, "dc": Fraction(0), "ac": Fraction(0), "phase": Fraction(0)}
        rest = tok[3:]
        i = 0
        while i < len(rest):
            t = rest[i]
            tl = t.lower()
            if "=" in t:
                key, val = tl.split("=", 1)
                if key != "rser":
                    raise ValueError(f"{name}: the parameter {key} is not supported")
                p["rser"] = spice_number(val)
            elif tl == "dc" and kind in "VI":
                p["dc"] = spice_number(rest[i + 1])
                i += 1
            elif tl == "ac" and kind in "VI":
                p["ac"] = spice_number(rest[i + 1])
                if i + 2 < len(rest) and "=" not in rest[i + 2] and \
                        rest[i + 2].lower() not in ("dc", "ac"):
                    p["phase"] = spice_number(rest[i + 2])
                    i += 1
                i += 1
            elif p["value"] is None and kind in "RLC":
                p["value"] = spice_number(t)
            elif kind in "VI" and i == 0:
                p["dc"] = spice_number(t)
            else:
                raise ValueError(f"{name}: cannot read {t!r}")
            i += 1
        if kind in "RLC" and p["value"] is None:
            raise ValueError(f"{name}: no value")
        parts.append(p)
    return parts


def _pi() -> Fraction:
    return Fraction(round(math.pi * 10 ** PI_DIGITS), 10 ** PI_DIGITS)


def _phasor(mag: Fraction, phase_deg: Fraction) -> tuple[Fraction, Fraction]:
    """A phasor from its size and angle (degrees), rounded to fractions when the angle is not
    a multiple of 90 degrees."""
    ph = phase_deg % 360
    exact = {0: (1, 0), 90: (0, 1), 180: (-1, 0), 270: (0, -1)}
    if ph in exact:
        c, s = exact[ph]
        return mag * c, mag * s
    a = math.radians(float(ph))
    return (mag * Fraction(round(math.cos(a) * 10 ** PI_DIGITS), 10 ** PI_DIGITS),
            mag * Fraction(round(math.sin(a) * 10 ** PI_DIGITS), 10 ** PI_DIGITS))


def spice_circuit_certificate(netlist, *, analysis="dc", current_limit, voltage_limit,
                              ground=("0", "gnd")) -> tuple[dict, dict]:
    """A ``circuit`` certificate from a SPICE netlist (its text, or a path to a ``.cir`` /
    ``.net`` / ``.sp`` file), solved exactly. Returns ``(certificate, names)``: ``names`` gives
    ``"nodes"`` (node number → name) and ``"branches"`` (branch number → part name).

    ``analysis``: ``"dc"`` or ``("ac", frequency_in_Hz)``. ``current_limit``: the largest
    current allowed in each part (one number, or a dict by part name, peak values).
    ``voltage_limit``: the largest voltage allowed at each node, from ground (one number, or a
    dict by node name). The checker then proves that every current and voltage is within its
    limit, in every solution of the circuit."""
    from . import Branch, circuit_certificate
    text = netlist
    if isinstance(netlist, Path) or (isinstance(netlist, str) and "\n" not in netlist):
        text = Path(netlist).read_text(encoding="utf-8")
    parts = spice_parse(text)
    ac = analysis != "dc"
    if ac:
        if not (isinstance(analysis, tuple) and analysis[0] == "ac"):
            raise ValueError('analysis must be "dc" or ("ac", frequency)')
        omega = 2 * _pi() * Fraction(str(analysis[1]))
    gnd = {g.lower() for g in ground}
    nodes = ["0"]

    def node(nm):
        if nm.lower() in gnd:
            return 0
        if nm not in nodes:
            nodes.append(nm)
        return nodes.index(nm)

    def lim(table, key, what):
        v = table.get(key) if isinstance(table, dict) else table
        if v is None:
            raise ValueError(f"{what} {key}: no limit given")
        return Fraction(str(v)) if isinstance(v, float) else Fraction(v)
    branches, names, inj = [], [], {}
    for p in parts:
        a, b = node(p["n1"]), node(p["n2"])
        t = p["type"]
        if t == "I":
            val = _phasor(p["ac"], p["phase"]) if ac else (p["dc"], Fraction(0))
            # SPICE: the current flows from n1 through the source to n2.
            for nd, sgn in ((b, 1), (a, -1)):
                if nd != 0:
                    old = inj.get(nd, (0, 0))
                    inj[nd] = (old[0] + sgn * val[0], old[1] + sgn * val[1])
            continue
        if t == "C" and not ac:
            continue                                     # open in DC
        if t == "R":
            r, x, src = p["value"], Fraction(0), (0, 0)
            if r <= 0:
                raise ValueError(f"{p['name']}: the resistance must be positive")
        else:
            if p["rser"] is None or p["rser"] <= 0:
                raise ValueError(f"{p['name']}: give its series resistance with Rser= (the "
                                 "circuit check needs a positive resistance in every branch)")
            r = p["rser"]
            x = Fraction(0)
            src = (0, 0)
            if t == "L" and ac:
                x = omega * p["value"]
            elif t == "C":
                x = -1 / (omega * p["value"])
            elif t == "V":
                src = _phasor(p["ac"], p["phase"]) if ac else (p["dc"], Fraction(0))
                a, b = b, a       # the source raises n1 above n2: it pushes current from n2
        branches.append(Branch(u=a, v=b, r=r, x=x, source=src,
                               limit=lim(current_limit, p["name"], "part")))
        names.append(p["name"])
    vlims = [lim(voltage_limit, nm, "node") for nm in nodes]
    cert = circuit_certificate(branches, vlims, ground=0, injections=inj)
    return cert, {"nodes": nodes, "branches": names}

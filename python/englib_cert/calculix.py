"""Reader of the results of CalculiX: ``.frd`` (values at the nodes) and ``.dat`` (printed tables).

It reads the files that ``ccx`` writes, with the standard library only. A file that is cut short or
holds something that is not a number is refused, never repaired. The reader is a producer's tool:
nothing it returns is trusted, the checker tests the certificate made from it.

An ``.frd`` file holds about six digits of every number, also of the coordinates of the nodes. Take
the mesh from the input file (``inp_tetrahedra``) and only the values from the result:

    mesh = inp_tetrahedra("part.inp", elset="PART")
    U = frd_values(read_frd("part.frd"), "NDTEMP", mesh["numbers"], nodes=mesh["nodes"])

The rounding of the values needs no care: a proved bound is about the values in the certificate,
rounded or not."""

from __future__ import annotations

import math
import re
import struct
from pathlib import Path

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "frd_times",
    "frd_values",
    "read_dat",
    "read_frd",
]

#: Number of nodes of each type of element of an ``.frd`` file (1: brick with 8 nodes, …).
_NODES = {1: 8, 2: 6, 3: 4, 4: 20, 5: 15, 6: 10, 7: 3, 8: 6, 9: 4, 10: 8, 11: 2, 12: 3}
#: Width of a node or element number in a text block, by the format written in its header.
_WIDTH = {0: 5, 1: 10}
#: Width of a real number in a text block, and how many of them a line holds.
_REAL, _PER_LINE = 12, 6
#: Letter and size of a real number in a binary block, by the format written in its header.
_BINARY = {2: ("f", 4), 3: ("d", 8)}
#: Two coordinates are the same when they differ by less than this part of the size of the mesh:
#: an ``.frd`` file in text holds six digits.
_SAME = 1e-5
#: Two times are the same when they differ by less than this part of the larger.
_SAME_TIME = 1e-6


class _Frd:
    """The bytes of an ``.frd`` file, read from the front."""

    def __init__(self, data: bytes):
        self.data, self.at, self.number = data, 0, 0

    def line(self) -> str | None:
        """The next line, or ``None`` at the end."""
        if self.at >= len(self.data):
            return None
        end = self.data.find(b"\n", self.at)
        end = len(self.data) if end < 0 else end
        out = self.data[self.at:end].rstrip(b"\r").decode("latin-1")
        self.at, self.number = end + 1, self.number + 1
        return out

    def fail(self, what: str):
        raise ValueError(f"frd: line {self.number}: {what}")

    def need(self) -> str:
        line = self.line()
        if line is None:
            raise ValueError("frd: the file is cut short")
        return line

    def take(self, layout: str) -> tuple:
        """The numbers of a binary record."""
        size = struct.calcsize(layout)
        part = self.data[self.at:self.at + size]
        if len(part) != size:
            raise ValueError("frd: the file is cut short")
        self.at += size
        return struct.unpack(layout, part)

    def whole(self, text: str) -> int:
        try:
            return int(text)
        except ValueError:
            return self.fail(f"not a whole number: {text.strip()!r}")

    def real(self, text: str) -> float:
        try:
            v = float(text)
        except ValueError:
            v = math.nan
        return v if math.isfinite(v) else self.fail(f"not a number: {text.strip()!r}")

    def rows(self, count: int, parts: int, form: int) -> dict:
        """``count`` nodes with ``parts`` real numbers each."""
        out = {}
        if form in _BINARY:
            layout = f"<i{parts}{_BINARY[form][0]}"
            for _ in range(count):
                n, *v = self.take(layout)
                if n in out or not all(map(math.isfinite, v)):
                    self.fail(f"node {n}: given twice, or not a number")
                out[n] = tuple(v)
            return out
        if form not in _WIDTH:
            self.fail(f"format {form} is not known")
        start = 3 + _WIDTH[form]
        while (line := self.need())[:3] != " -3":
            if line[:3] != " -1":
                self.fail("expected the values of a node")
            n, v = self.whole(line[3:start]), []
            while True:
                here = min(_PER_LINE, parts - len(v))
                v += [self.real(line[start + _REAL * i:start + _REAL * (i + 1)])
                      for i in range(here)]
                if len(v) == parts:
                    break
                line = self.need()
                if line[:3] != " -2":
                    self.fail(f"node {n}: {parts} values expected")
            if n in out:
                self.fail(f"node {n} is given twice")
            out[n] = tuple(v)
        if len(out) != count:
            self.fail(f"{count} nodes announced, {len(out)} found")
        return out

    def elements(self, count: int, form: int) -> dict:
        """``count`` elements: number to ``(type, nodes)``."""
        out = {}

        def add(n, kind, nodes):
            if kind not in _NODES:
                self.fail(f"element {n}: type {kind} is not known")
            if n in out or len(nodes) != _NODES[kind]:
                self.fail(f"element {n}: given twice, or a wrong number of nodes")
            out[n] = (kind, nodes)
        if form in _BINARY:
            for _ in range(count):
                n, kind, _, _ = self.take("<4i")
                add(n, kind, self.take(f"<{_NODES.get(kind, 0)}i"))
            return out
        if form not in _WIDTH:
            self.fail(f"format {form} is not known")
        width, line = _WIDTH[form], self.need()
        while line[:3] != " -3":
            if line[:3] != " -1":
                self.fail("expected an element")
            n, kind = self.whole(line[3:3 + width]), self.whole(line[3 + width:8 + width])
            nodes = []
            while (line := self.need())[:3] == " -2":
                text = line[3:].rstrip()
                nodes += [self.whole(text[i:i + width]) for i in range(0, len(text), width)]
            add(n, kind, tuple(nodes))
        if len(out) != count:
            self.fail(f"{count} elements announced, {len(out)} found")
        return out


def read_frd(path) -> dict:
    """The content of an ``.frd`` file, in text or binary form:

    * ``nodes``: number to ``(x, y, z)``, with about six digits in the text form;
    * ``elements``: number to ``(type, node numbers)``, with the types and the order of the file
      (3 is the tetrahedron with four nodes);
    * ``results``: one dict for each block of values, in the order of the file, with ``name``
      (``"NDTEMP"`` temperatures, ``"DISP"`` displacements, ``"STRESS"``, …), ``time`` (the
      frequency or the load factor for these analyses), ``parts`` (names of the components) and
      ``values`` (node number to a tuple).

    Values that the solver gives inside the elements (stress, heat flux) are in this file as
    averages at the nodes, made by the solver."""
    f = _Frd(Path(path).read_bytes())
    nodes, elements, results = {}, {}, []
    ended = False
    while (line := f.line()) is not None:
        key = line[:6].strip()
        if key == "9999":
            ended = True
            break
        if key in ("2C", "3C"):
            words = line.split()
            if len(words) != 3:
                f.fail("not the head of a mesh")
            count, form = f.whole(words[1]), f.whole(words[2])
            if key == "2C":
                if nodes:
                    f.fail("a second mesh")
                nodes = f.rows(count, 3, form)
            else:
                elements.update(f.elements(count, form))
        elif key == "100C" or line.startswith("  100C"):
            time, count, form = (f.real(line[12:24]), f.whole(line[24:36]), f.whole(line[73:75]))
            head = f.need()
            if head[:3] != " -4":
                f.fail("expected the name of the values")
            name, announced = head[5:13].strip(), f.whole(head[13:18])
            parts = []
            for _ in range(announced):
                row = f.need()
                if row[:3] != " -5":
                    f.fail("expected the name of a component")
                if row[33:38].strip() in ("", "0"):         # 1: computed by the viewer, not here
                    parts.append(row[5:13].strip())
            results.append({"name": name, "time": time, "parts": parts,
                            "values": f.rows(count, len(parts), form)})
        elif not (line[:5].strip() in ("1C", "1U", "1P") or line[4:6] in ("1C", "1U", "1P")
                  or not line.strip()):
            f.fail(f"not read: {line[:20]!r}")
    if not ended:
        raise ValueError("frd: the file is cut short: no end mark")
    return {"nodes": nodes, "elements": elements, "results": results}


def frd_times(result, name) -> list[float]:
    """The times at which ``result`` (from ``read_frd``) has the values ``name``."""
    return [r["time"] for r in result["results"] if r["name"] == name]


def frd_values(result, name, numbers, *, time=None, nodes=None) -> list:
    """The values ``name`` (``"NDTEMP"``, ``"DISP"``, …) of a result from ``read_frd`` at the nodes
    ``numbers``, in this order: numbers, or tuples when there are several components. ``numbers``
    and ``nodes`` come from ``inp_tetrahedra``; with ``nodes``, the coordinates in the result must
    be the same (a result of another mesh is refused). ``time`` is needed when there are several."""
    found = [r for r in result["results"] if r["name"] == name]
    if not found:
        names = sorted({r["name"] for r in result["results"]})
        raise ValueError(f"frd: no values {name!r}; there are {', '.join(names) or 'none'}")
    if time is not None:
        found = [r for r in found
                 if abs(r["time"] - time) <= _SAME_TIME * max(abs(r["time"]), abs(time))]
    if len(found) != 1:
        raise ValueError(f"frd: {len(found)} blocks of {name!r} at the time {time}; the times are "
                         f"{frd_times(result, name)}")
    values = found[0]["values"]
    for n in numbers:
        if n not in values:
            raise ValueError(f"frd: no value {name!r} at node {n}")
    if nodes is not None:
        size = max((abs(float(x)) for p in nodes for x in p), default=0.0)
        for n, p in zip(numbers, nodes, strict=True):
            there = result["nodes"].get(n)
            if there is None or any(abs(float(x) - y) > _SAME * size for x, y in zip(p, there)):
                raise ValueError(f"frd: node {n} is at another place: a result of another mesh")
    rows = [values[n] for n in numbers]
    return [r[0] for r in rows] if len(found[0]["parts"]) == 1 else rows


#: The title of a table of a ``.dat`` file, such as
#: ``displacements (vx,vy,vz) for set NREF and time  0.1000000E+01``.
_TITLE = re.compile(r"\s*(\S.*?)\s*(?:\(([^)]*)\)\s*)?for set (\S+)(?: and time\s+(\S+))?\s*$")


def read_dat(path) -> dict:
    """The tables in a ``.dat`` file (``*NODE PRINT``, ``*EL PRINT``): ``tables`` is a list of dicts
    with ``what`` (such as ``"displacements"`` or ``"total force"``), ``parts`` (names of the
    columns, as written), ``set``, ``time`` and ``rows``, lists of numbers that start with the
    number of the node or element if the file gives one. ``skipped`` has the lines that belong to no
    such table (headings of the steps, lists of frequencies, …)."""
    tables, skipped, open_table = [], [], None
    for number, line in enumerate(Path(path).read_text(encoding="latin-1").splitlines(), 1):
        if not line.strip():
            continue
        title = _TITLE.match(line)
        if title:
            what, parts, name, time = title.groups()
            open_table = {"what": what, "set": name, "rows": [],
                          "parts": [p.strip() for p in parts.split(",")] if parts else [],
                          "time": None if time is None else float(time)}
            tables.append(open_table)
            continue
        words = line.split()
        if open_table is not None and re.fullmatch(r"[-+]?[0-9.]+(E[-+]?[0-9]+)?", words[0]):
            try:
                row = [int(w) if w.isdigit() else float(w) for w in words]
            except ValueError:
                raise ValueError(f"dat: line {number}: not a row of numbers") from None
            if not all(map(math.isfinite, row)):
                raise ValueError(f"dat: line {number}: not a number")
            open_table["rows"].append(row)
            continue
        if open_table is not None and re.search(r"nan|inf|\*\*", line, re.IGNORECASE):
            raise ValueError(f"dat: line {number}: not a number")
        open_table = None
        skipped.append(line.strip())
    return {"tables": tables, "skipped": skipped}

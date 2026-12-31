"""Reader of VTK unstructured grids (``.vtu``), the result files of many solvers.

It reads the points, the cells and the values at the points and cells, with the standard library
only. The reader is a producer's tool: nothing it returns is trusted, the checker tests the
certificate made from it."""

from __future__ import annotations

import base64
import re
import struct
import xml.etree.ElementTree as ET
import zlib
from fractions import Fraction
from pathlib import Path

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "read_vtu",
    "vtu_triangles",
]

#: The letters of ``struct`` for the number types of VTK.
_TYPES = {"Int8": "b", "UInt8": "B", "Int16": "h", "UInt16": "H", "Int32": "i", "UInt32": "I",
          "Int64": "q", "UInt64": "Q", "Float32": "f", "Float64": "d"}
#: The number of a triangle with three nodes among the cell types of VTK.
_TRIANGLE = 5


def _unpack(raw: bytes, letter: str, order: str) -> list:
    size = struct.calcsize(letter)
    if len(raw) % size:
        raise ValueError("vtu: a data array does not hold a whole number of values")
    return list(struct.unpack(f"{order}{len(raw) // size}{letter}", raw))


def _blocks(data: bytes, head: str, order: str, packed: bool, coded: bool) -> bytes:
    """The bytes of one binary array: after its header, in base64 if ``coded``, in compressed blocks
    if ``packed``."""
    width = struct.calcsize(head)

    def take(start: int, n: int) -> tuple[bytes, int]:
        """``n`` bytes from position ``start``, and the position after them."""
        if not coded:
            part, end = data[start:start + n], start + n
        else:
            end = start + 4 * ((n + 2) // 3)
            part = base64.b64decode(data[start:end])[:n]
        if len(part) != n:
            raise ValueError("vtu: a data array is cut short")
        return part, end
    if not packed:
        size = struct.unpack(order + head, take(0, width)[0])[0]
        return take(0, width + size)[0][width:]
    count = struct.unpack(order + head, take(0, width)[0])[0]
    header, at = take(0, width * (3 + count))
    sizes = struct.unpack(f"{order}{3 + count}{head}", header)[3:]
    body = take(at, sum(sizes))[0]
    out, start = [], 0
    for size in sizes:
        out.append(zlib.decompress(body[start:start + size]))
        start += size
    return b"".join(out)


def read_vtu(path) -> dict:
    """The content of a ``.vtu`` file: ``points`` (lists of 3 numbers), ``cells`` (lists of node
    numbers), ``types`` (the VTK number of each cell type), ``point_data`` and ``cell_data`` (by
    name; an array with several components is a list of lists). Text, base64 and raw data are read,
    compressed with zlib or not. One piece only: a file from a parallel run has to be merged
    first."""
    text = Path(path).read_bytes()
    raw = None
    found = re.search(rb'<AppendedData[^>]*encoding="(\w+)"[^>]*>\s*_', text)
    if found:
        end = text.rindex(b"</AppendedData>")
        raw = (found.group(1) == b"base64", text[found.end():end])
        text = text[:found.end() - 1] + text[end:]
    if b"<!DOCTYPE" in text or b"<!ENTITY" in text:
        raise ValueError("vtu: a document type is not expected in this file")
    root = ET.fromstring(text)
    if root.tag != "VTKFile" or root.get("type") != "UnstructuredGrid":
        raise ValueError("vtu: not a VTK unstructured grid")
    order = "<" if root.get("byte_order", "LittleEndian") == "LittleEndian" else ">"
    head = _TYPES[root.get("header_type", "UInt32")]
    packer = root.get("compressor")
    if packer not in (None, "vtkZLibDataCompressor"):
        raise ValueError(f"vtu: the compression {packer} is not read (zlib is)")
    pieces = root.findall("UnstructuredGrid/Piece")
    if len(pieces) != 1:
        raise ValueError(f"vtu: one piece is read, this file has {len(pieces)}")

    def array(a) -> list:
        letter = _TYPES.get(a.get("type"))
        if letter is None:
            raise ValueError(f"vtu: the number type {a.get('type')} is not read")
        form = a.get("format", "ascii")
        if form == "ascii":
            kind = float if letter in "fd" else int
            v = [kind(x) for x in (a.text or "").split()]
        elif form == "binary":
            data = "".join((a.text or "").split()).encode()
            v = _unpack(_blocks(data, head, order, packer is not None, True), letter, order)
        elif form == "appended" and raw is not None:
            data = raw[1][int(a.get("offset")):]
            v = _unpack(_blocks(data, head, order, packer is not None, raw[0]), letter, order)
        else:
            raise ValueError(f"vtu: the data format {form} is not read")
        n = int(a.get("NumberOfComponents") or 1)
        return v if n == 1 else [v[i:i + n] for i in range(0, len(v), n)]

    def named(tag: str) -> dict:
        part = pieces[0].find(tag)
        return {} if part is None else {a.get("Name"): array(a) for a in part.findall("DataArray")}
    points = pieces[0].find("Points/DataArray")
    cells = named("Cells")
    if points is None or not {"connectivity", "offsets", "types"} <= set(cells):
        raise ValueError("vtu: the points or the cells are missing")
    ends = cells["offsets"]
    return {"points": array(points),
            "cells": [cells["connectivity"][a:b] for a, b in zip([0] + ends, ends)],
            "types": cells["types"], "point_data": named("PointData"),
            "cell_data": named("CellData")}


def vtu_triangles(path, field: str, *, digits: int = 9) -> tuple[list, list, list]:
    """``(nodes, triangles, values)`` of a plane result on triangles with three nodes, ready for
    ``tri_error_certificate``: the nodes as fractions rounded to ``digits`` decimals (``1/3`` is
    not a decimal, so check that rounding does not matter), the triangles counterclockwise, and the
    values of ``field`` at the nodes. Nodes that no triangle uses are left out."""
    m = read_vtu(path)
    if field not in m["point_data"]:
        raise ValueError(f"vtu: no field {field!r} at the points; there are "
                         f"{', '.join(map(repr, m['point_data'])) or 'none'}")
    if any(p[2] != 0 for p in m["points"]):
        raise ValueError("vtu: the mesh is not in the plane z = 0")
    # lower-dimensional cells (points and lines, types 1 to 4) mark parts of the boundary
    other = {t for t in m["types"] if t != _TRIANGLE and t > 4}
    if other:
        raise ValueError(f"vtu: only triangles with three nodes are read, not cell types {other}")
    raw = [c for c, t in zip(m["cells"], m["types"]) if t == _TRIANGLE]
    used = sorted({n for c in raw for n in c})
    new = {n: i for i, n in enumerate(used)}
    nodes = [tuple(Fraction(round(m["points"][n][a] * 10 ** digits), 10 ** digits)
                   for a in (0, 1)) for n in used]
    triangles = []
    for c in raw:
        a, b, d = (new[n] for n in c)
        (x0, y0), (x1, y1), (x2, y2) = nodes[a], nodes[b], nodes[d]
        turn = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
        triangles.append((a, b, d) if turn > 0 else (a, d, b))
    values = m["point_data"][field]
    return nodes, triangles, [float(values[n]) for n in used]

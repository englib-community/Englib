"""Reader of the meshes in input files of Abaqus and CalculiX (``.inp``).

It reads nodes, elements and sets, with the standard library only. Whatever would change the mesh
and is not read (moved instances, included files, generated nodes, other coordinate systems) is
refused, never skipped. The reader is a producer's tool: nothing it returns is trusted, the
checker tests the certificate made from it."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "faces_between",
    "inp_tetrahedra",
    "inp_triangles",
    "read_inp",
    "sides_between",
]

#: Keywords that make or move nodes and elements in ways that are not read.
_REFUSED = {"INCLUDE", "NGEN", "NFILL", "NCOPY", "NMAP", "ELGEN", "ELCOPY", "SYSTEM",
            "SUBMODEL", "IMPORT"}
#: Plane triangles with three nodes: stress, shell, membrane, heat.
_TRIANGLES = {"CPS3", "CPE3", "CPEG3", "S3", "S3R", "STRI3", "M3D3", "DC2D3", "DS3"}
#: Triangles of bodies of revolution: their equations have the radius in them.
_AXISYMMETRIC = {"CAX3", "DCAX3"}
#: Tetrahedra with four nodes: stress, heat.
_TETRAHEDRA = {"C3D4", "DC3D4"}
#: The corner opposite each face of a tetrahedron: S1 has the nodes 1-2-3, S2 1-4-2, S3 2-4-3 and
#: S4 3-4-1 (both programs number them so).
_OPPOSITE = {"S1": 3, "S2": 2, "S3": 0, "S4": 1}


def _statements(text: str):
    """Each keyword line with its options and its data lines: ``(keyword, options, lines)``."""
    current, open_line = None, None
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("**"):
            continue
        if open_line is None and not line.startswith("*"):
            if current is None:
                raise ValueError(f"inp: line {number}: data before the first keyword")
            current[2].append((number, line))
            continue
        if open_line is not None:
            line = open_line + line
        open_line = line if line.endswith(",") else None
        if open_line is not None:
            continue
        if current is not None:
            yield current
        name, *options = (p.strip() for p in line[1:].split(","))
        pairs = (o.partition("=") for o in options if o)
        current = (" ".join(name.upper().split()),
                   {k.strip().upper(): v.strip().strip('"').upper() for k, _, v in pairs}, [])
    if open_line is not None:
        raise ValueError("inp: the file ends within a keyword line")
    if current is not None:
        yield current


def _cells(line: str) -> list[str]:
    return [c.strip() for c in line.rstrip(",").split(",")]


def _members(options, lines, sets) -> list[int]:
    """The numbers in an ``*NSET`` or ``*ELSET``; a name stands for a set defined before."""
    out = []
    for number, line in lines:
        cells = [c for c in _cells(line) if c]
        if "GENERATE" in options:
            if len(cells) not in (2, 3):
                raise ValueError(f"inp: line {number}: GENERATE needs first, last and step")
            first, last, step = (*map(int, cells), 1)[:3]
            if step <= 0 or (last - first) % step:
                raise ValueError(f"inp: line {number}: the last number is not reached")
            out += range(first, last + 1, step)
            continue
        for c in cells:
            if c.lstrip("+-").isdigit():
                out.append(int(c))
            elif c.strip('"').upper() in sets:
                out += sets[c.strip('"').upper()]
            else:
                raise ValueError(f"inp: line {number}: no set {c!r} before this line")
    return out


def read_inp(path) -> dict:
    """The mesh in an ``.inp`` file: ``nodes`` (number to ``(x, y, z)``, as the exact decimals in
    the file), ``elements`` (number to ``(type, node numbers)``), ``nsets`` and ``elsets`` (name in
    capitals to numbers, sorted), ``surfaces`` (name in capitals to pairs of an element number and
    a face label such as ``"S1"``; an empty label stands for the faces no other element shares),
    and ``skipped``: the keywords that were not read (materials, steps, loads, and surfaces made of
    nodes or of other surfaces). One part, placed where it was drawn."""
    nodes, elements, nsets, elsets, skipped = {}, {}, {}, {}, []
    drawn = {}                      # the lines of each surface: its sets may come later
    parts = instances = 0

    def add(sets, name, numbers):
        sets[name] = sorted(set(sets.get(name, [])) | set(numbers))
    text = Path(path).read_text(encoding="utf-8", errors="replace")
    for key, options, lines in _statements(text):
        if key in _REFUSED:
            raise ValueError(f"inp: *{key} is not read, and it can change the mesh")
        if key == "PART":
            parts += 1
        elif key == "INSTANCE":
            instances += 1
            if lines:
                raise ValueError("inp: an instance that is moved or turned is not read")
        elif key == "NODE":
            if options.get("SYSTEM", "R") != "R" or "INPUT" in options:
                raise ValueError("inp: nodes in another coordinate system or file are not read")
            here = []
            for number, line in lines:
                n, *xyz = _cells(line)
                try:
                    point = tuple(Fraction(c or 0) for c in (xyz + ["0", "0"])[:3])
                    here.append(int(n))
                except ValueError:
                    raise ValueError(f"inp: line {number}: not a node") from None
                if nodes.setdefault(here[-1], point) != point:
                    raise ValueError(f"inp: line {number}: node {n} is given twice")
            if "NSET" in options:
                add(nsets, options["NSET"], here)
        elif key == "ELEMENT":
            if "TYPE" not in options or "INPUT" in options:
                raise ValueError("inp: *ELEMENT needs a type, and its data in this file")
            here, line = [], ""
            for number, part in lines:
                line += part
                if line.endswith(","):              # goes on in the next line
                    continue
                try:
                    n, *at = map(int, _cells(line))
                except ValueError:
                    raise ValueError(f"inp: line {number}: not an element") from None
                line = ""
                if n in elements:
                    raise ValueError(f"inp: line {number}: element {n} is given twice")
                elements[n] = (options["TYPE"], at)
                here.append(n)
            if line:
                raise ValueError("inp: the last element of a block is cut short")
            if "ELSET" in options:
                add(elsets, options["ELSET"], here)
        elif key in ("NSET", "ELSET"):
            sets = nsets if key == "NSET" else elsets
            if key not in options or "ELSET" in options and key == "NSET":
                raise ValueError(f"inp: this form of *{key} is not read")
            add(sets, options[key], _members(options, lines, sets))
        elif (key == "SURFACE" and options.get("TYPE", "ELEMENT") == "ELEMENT"
              and "NAME" in options and "COMBINE" not in options):
            if options["NAME"] in drawn:
                raise ValueError(f"inp: surface {options['NAME']} is given twice")
            drawn[options["NAME"]] = lines
        elif key not in skipped:
            skipped.append(key)
    if parts > 1 or instances > 1:
        raise ValueError("inp: one part, placed once, is read")
    for n, (_, at) in elements.items():
        for a in at:
            if a not in nodes:
                raise ValueError(f"inp: element {n}: no node {a}")
    surfaces = {}
    for name, lines in drawn.items():
        faces = set()
        for number, line in lines:
            what, *label = _cells(line)
            faces |= {(n, label[0].upper() if label else "")
                      for n in _members({}, [(number, what)], elsets)}
        surfaces[name] = sorted(faces)
    return {"nodes": nodes, "elements": elements, "nsets": nsets, "elsets": elsets,
            "surfaces": surfaces, "skipped": skipped}


def _chosen(m, elset) -> list[int]:
    """The numbers of the elements of a set, or of all."""
    if elset is None:
        return sorted(m["elements"])
    if elset.upper() not in m["elsets"]:
        raise ValueError(f"inp: no element set {elset!r}; there are "
                         f"{', '.join(m['elsets']) or 'none'}")
    for n in m["elsets"][elset.upper()]:
        if n not in m["elements"]:
            raise ValueError(f"inp: element set {elset!r}: no element {n}")
    return m["elsets"][elset.upper()]


def _indices(sets, place) -> dict:
    """The sets with numbers of the file replaced by places in a list; others are left out."""
    return {s: [place[n] for n in v if n in place] for s, v in sets.items()}


def inp_triangles(path, *, elset: str | None = None) -> dict:
    """A plane mesh of triangles with three nodes from an ``.inp`` file, ready for
    ``tri_error_certificate``: ``nodes`` (exact, as written), ``triangles`` (counterclockwise),
    ``nsets`` and ``elsets`` (names to indices into these two lists) and ``numbers``, the number in
    the file of each node, to look up results. ``elset`` keeps the elements of one set. Every
    other type of element is refused."""
    m = read_inp(path)
    chosen = _chosen(m, elset)
    types = {m["elements"][n][0] for n in chosen}
    if types & _AXISYMMETRIC:
        raise ValueError("inp: a body of revolution is not a plane problem")
    if types - _TRIANGLES or not types:
        raise ValueError("inp: only plane triangles with three nodes are read, not "
                         f"{', '.join(sorted(types - _TRIANGLES)) or 'an empty set'}")
    used = sorted({a for n in chosen for a in m["elements"][n][1]})
    new = {n: i for i, n in enumerate(used)}
    if any(m["nodes"][n][2] != 0 for n in used):
        raise ValueError("inp: the mesh is not in the plane z = 0")
    nodes = [m["nodes"][n][:2] for n in used]
    triangles = []
    for n in chosen:
        if len(m["elements"][n][1]) != 3:
            raise ValueError(f"inp: element {n}: need 3 nodes")
        a, b, c = (new[k] for k in m["elements"][n][1])
        (x0, y0), (x1, y1), (x2, y2) = nodes[a], nodes[b], nodes[c]
        turn = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
        if turn == 0:
            raise ValueError(f"inp: element {n}: its corners lie on a line")
        triangles.append((a, b, c) if turn > 0 else (a, c, b))
    place = {n: k for k, n in enumerate(chosen)}
    return {"nodes": nodes, "triangles": triangles, "numbers": used,
            "nsets": _indices(m["nsets"], new), "elsets": _indices(m["elsets"], place)}


def inp_tetrahedra(path, *, elset: str | None = None) -> dict:
    """A mesh of tetrahedra with four nodes from an ``.inp`` file, ready for
    ``tet_error_certificate``: ``nodes`` (exact, as written), ``tetrahedra`` (signed volume above
    0), ``nsets`` and ``elsets`` (names to indices into these two lists), ``surfaces`` (names to
    faces ``(tetrahedron, face)``, face ``i`` opposite corner ``i``, for ``fixed`` and
    ``tet_spread``) and ``numbers``, the number in the file of each node, to look up results.
    ``elset`` keeps the elements of one set. Every other type of element is refused, also
    tetrahedra with ten nodes."""
    from .tet import _six_volumes, tet_boundary, tet_orient
    m = read_inp(path)
    chosen = _chosen(m, elset)
    types = {m["elements"][n][0] for n in chosen}
    if types - _TETRAHEDRA or not types:
        raise ValueError("inp: only tetrahedra with four nodes are read, not "
                         f"{', '.join(sorted(types - _TETRAHEDRA)) or 'an empty set'}")
    used = sorted({a for n in chosen for a in m["elements"][n][1]})
    new = {n: i for i, n in enumerate(used)}
    nodes = [m["nodes"][n] for n in used]
    drawn = []                      # the corners in the order of the file, which names the faces
    for n in chosen:
        t = tuple(new[a] for a in m["elements"][n][1])
        if len(t) != 4:
            raise ValueError(f"inp: element {n}: need 4 nodes")
        if _six_volumes([nodes[a] for a in t]) == 0:
            raise ValueError(f"inp: element {n}: its corners lie in a plane")
        drawn.append(t)
    tetrahedra = [tuple(t) for t in tet_orient(nodes, drawn)]
    place = {n: k for k, n in enumerate(chosen)}
    edge = tet_boundary(tetrahedra) if any(not label for v in m["surfaces"].values()
                                           for _, label in v) else []
    surfaces = {}
    for name, faces in m["surfaces"].items():
        out = set()
        free = {place[n] for n, label in faces if n in place and not label}
        out |= {g for g in edge if g[0] in free}
        for n, label in faces:
            if n not in place or not label:
                continue
            if label not in _OPPOSITE:
                raise ValueError(f"inp: surface {name}: a tetrahedron has no face {label!r}")
            k = place[n]
            out.add((k, tetrahedra[k].index(drawn[k][_OPPOSITE[label]])))
        surfaces[name] = sorted(out)
    return {"nodes": nodes, "tetrahedra": tetrahedra, "numbers": used, "surfaces": surfaces,
            "nsets": _indices(m["nsets"], new), "elsets": _indices(m["elsets"], place)}


def sides_between(triangles, nodes) -> tuple[list, list]:
    """The sides on the edge of the mesh, as ``(triangle, side)``: those with both ends among
    ``nodes`` (a node set, such as the nodes of a support), and all the others. Look at the first
    list: a side that cuts a corner between two supported edges is in it too."""
    from .tri import tri_boundary
    chosen = set(nodes)
    held, rest = [], []
    for k, i in tri_boundary(triangles):
        ends = {triangles[k][i], triangles[k][(i + 1) % 3]}
        (held if ends <= chosen else rest).append((k, i))
    return held, rest


def faces_between(tetrahedra, nodes) -> tuple[list, list]:
    """The faces on the surface of the mesh, as ``(tetrahedron, face)``: those with all corners
    among ``nodes`` (a node set, such as the nodes of a support), and all the others. Look at the
    first list: a face that cuts a corner between two supported surfaces is in it too."""
    from .tet import tet_boundary
    chosen = set(nodes)
    held, rest = [], []
    for k, i in tet_boundary(tetrahedra):
        corners = {a for j, a in enumerate(tetrahedra[k]) if j != i}
        (held if corners <= chosen else rest).append((k, i))
    return held, rest

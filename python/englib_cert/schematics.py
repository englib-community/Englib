"""Checks on data exported from diagrams and models: ``flow-network-balance`` (P&ID, HVAC),
``logic-schematic`` (logic netlists) and ``model-references`` (building models).

The producer only collects the data; the Lean checker decides, and says what is wrong. Reading a
drawing or a model is the "extraction step": the checker cannot see the drawing, so it lists
that step under "evidence still needed".

Optional readers: ``logic_schematic_from_yosys`` reads the JSON netlist written by Yosys
(``write_json``, no extra package); ``model_references_from_ifc`` reads an IFC file with the
optional package ``ifcopenshell``.

Numbers may be given as ints, Fractions, strings (``"0.1"``) or floats; a float is read through
its decimal text, so ``0.1`` becomes exactly ``1/10``.
"""

from __future__ import annotations

import csv
import itertools
import json
from fractions import Fraction

from ._common import fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "flow_network_certificate",
    "flow_network_from_csv",
    "logic_schematic_certificate",
    "logic_schematic_from_yosys",
    "logic_truth_table",
    "model_references_certificate",
    "model_references_from_ifc",
]


def _rat(x) -> dict:
    x = Fraction(repr(x)) if isinstance(x, float) else Fraction(x)
    return fraction_text(x)


# ---------------------------------------------------------------- flow-network-balance

_FLOW_VALUE = {"source": "flow", "sink": "flow", "vessel": "reliefLoad", "relief": "capacity"}


def flow_network_certificate(*, nodes, lines, unit=None, source=None) -> dict:
    """A ``flow-network-balance`` certificate from a P&ID or an HVAC diagram.

    ``nodes``: ``(id, type)`` or ``(id, type, value)`` tuples, or dicts. ``type`` is
    ``"source"`` or ``"sink"`` (``value``: the flow it gives or takes, at least 0),
    ``"junction"``, ``"vessel"`` (``value``: its relief load, from the relief study),
    ``"relief"`` (a safety valve or bursting disc; ``value``: its relieving capacity) or
    ``"disposal"`` (a flare or a vent).

    ``lines``: ``(id, from, to, flow)`` tuples, or dicts with also ``"capacity"`` and
    ``"isolation": True`` (a valve that can be closed; one locked or sealed open does not count).
    A line goes ``from`` → ``to`` in the direction of flow."""
    out_nodes = []
    for v in nodes:
        if isinstance(v, dict):
            d = dict(v)
        else:
            d = {"id": v[0], "type": v[1]}
            if len(v) > 2:
                d[_FLOW_VALUE[v[1]]] = v[2]
        for key in ("flow", "reliefLoad", "capacity"):
            if key in d:
                d[key] = _rat(d[key])
        out_nodes.append(d)
    out_lines = []
    for w in lines:
        d = dict(w) if isinstance(w, dict) else dict(zip(("id", "from", "to", "flow"), w))
        for key in ("flow", "capacity"):
            if key in d:
                d[key] = _rat(d[key])
        out_lines.append(d)
    cert = {"kind": "flow-network-balance"}
    if unit is not None:
        cert["unit"] = unit
    if source is not None:
        cert["source"] = source
    cert.update(nodes=out_nodes, lines=out_lines)
    return cert


def flow_network_from_csv(nodes_path, lines_path, *, unit=None) -> dict:
    """A ``flow-network-balance`` certificate from two tables (the line list and the equipment
    list of a P&ID). Nodes: columns ``id``, ``type``, ``value`` (may be empty). Lines: columns
    ``id``, ``from``, ``to``, ``flow``, ``capacity`` (may be empty), ``isolation`` (``yes`` or
    empty)."""
    nodes, lines = [], []
    with open(nodes_path, newline="", encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            v = (r.get("value") or "").strip()
            nodes.append((r["id"].strip(), r["type"].strip().lower()) + ((v,) if v else ()))
    with open(lines_path, newline="", encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            d = {"id": r["id"].strip(), "from": r["from"].strip(), "to": r["to"].strip(),
                 "flow": r["flow"].strip()}
            if (r.get("capacity") or "").strip():
                d["capacity"] = r["capacity"].strip()
            if (r.get("isolation") or "").strip().lower() in ("yes", "y", "true", "1"):
                d["isolation"] = True
            lines.append(d)
    return flow_network_certificate(nodes=nodes, lines=lines, unit=unit,
                                    source=f"{nodes_path}, {lines_path}")


# ---------------------------------------------------------------- logic-schematic

def logic_schematic_certificate(*, inputs, outputs, gates, flip_flops=(), max_fanout=None,
                                table=None, timing=None, source=None) -> dict:
    """A ``logic-schematic`` certificate from a netlist.

    ``gates``: ``(id, type, [input nets], output net)`` tuples, or dicts. ``type`` is ``and``,
    ``or``, ``nand``, ``nor``, ``xor``, ``xnor`` (two inputs or more), ``not`` or ``buf``.
    ``flip_flops``: ``(id, d net, q net)`` D flip-flops, or ``(id, d, q, init)`` with the
    value after reset (0 or 1). ``max_fanout``: the largest number of
    inputs a net may feed (from the data sheet of the logic family). ``table``: rows to check,
    as dicts with ``inputs``, ``state``, ``outputs``, ``next`` (strings of 0 and 1); see
    ``logic_truth_table`` to make them from a Python function. When the table lists every
    input and state in counting order (as ``logic_truth_table`` does by default), the checker
    proves that the schematic does exactly what the table says.

    ``timing`` (optional): a dict with ``period``, ``setup``, ``clockToQ``, ``inputDelay``,
    ``outputRequired`` (optional) and ``gateDelays`` (a dict from gate type to its longest
    delay; a gate may also carry its own ``"delay"``), all in one unit, from the data sheets.
    The checker then proves that every flip-flop input settles before the set-up time. For the
    hold check, add ``hold``, ``clockToQMin``, ``inputDelayMin`` and ``gateMinDelays`` (the
    shortest delays; a gate may carry its own ``"minDelay"``)."""
    cert = {"kind": "logic-schematic"}
    if source is not None:
        cert["source"] = source
    cert["inputs"] = list(inputs)
    cert["outputs"] = list(outputs)
    cert["gates"] = [dict(g) if isinstance(g, dict) else
                     {"id": g[0], "type": g[1], "inputs": list(g[2]), "output": g[3]}
                     for g in gates]
    if flip_flops:
        cert["flipFlops"] = [dict(f) if isinstance(f, dict) else
                             dict({"id": f[0], "d": f[1], "q": f[2]},
                                  **({"init": f[3]} if len(f) > 3 else {}))
                             for f in flip_flops]
    if max_fanout is not None:
        cert["maxFanout"] = int(max_fanout)
    if table:
        cert["table"] = list(table)
    if timing is not None:
        tables = ("gateDelays", "gateMinDelays")
        t = {k: (_rat(v) if k not in ("unit",) + tables else v) for k, v in timing.items()}
        for key in tables:
            if key in t:
                t[key] = [{"type": k, "delay": _rat(v)} for k, v in t[key].items()]
        cert["timing"] = t
    for g in cert["gates"]:
        for key in ("delay", "minDelay"):
            if key in g:
                g[key] = _rat(g[key])
    return cert


def _bits(bs) -> str:
    return "".join("1" if b else "0" for b in bs)


def logic_truth_table(cert, spec, *, rows=None) -> dict:
    """The certificate with a ``table`` made from ``spec``, the function the schematic should
    have: ``spec(inputs, state)`` gets two tuples of bools (in the order of ``inputs`` and
    ``flipFlops``) and returns ``(outputs, next_state)``, two sequences of bools. By default
    every row is listed (2 to the power of the number of inputs and flip-flops); ``rows`` may
    give a list of ``(inputs, state)`` to list instead. The checker then proves that the
    schematic gives these rows."""
    n_in, n_ff = len(cert["inputs"]), len(cert.get("flipFlops", []))
    if rows is None:
        rows = [(x[:n_in], x[n_in:]) for x in itertools.product((False, True),
                                                                 repeat=n_in + n_ff)]
    table = []
    for x, st in rows:
        out, nxt = spec(tuple(x), tuple(st))
        row = {"inputs": _bits(x), "outputs": _bits(out)}
        if n_ff:
            row.update(state=_bits(st), next=_bits(nxt))
        table.append(row)
    return {**cert, "table": table}


# Yosys gate cells (its internal gate library): how each becomes gates of the certificate.
# Each entry: list of (type, inputs, output) with pins A B C D S, "Y" the output, and "~k" a
# fresh inner net.
_YOSYS_GATES = {
    "$_BUF_": [("buf", "A", "Y")], "$_NOT_": [("not", "A", "Y")],
    "$_AND_": [("and", "AB", "Y")], "$_NAND_": [("nand", "AB", "Y")],
    "$_OR_": [("or", "AB", "Y")], "$_NOR_": [("nor", "AB", "Y")],
    "$_XOR_": [("xor", "AB", "Y")], "$_XNOR_": [("xnor", "AB", "Y")],
    "$_ANDNOT_": [("not", "B", "~1"), ("and", ["A", "~1"], "Y")],
    "$_ORNOT_": [("not", "B", "~1"), ("or", ["A", "~1"], "Y")],
    "$_MUX_": [("mux", "ABS", "Y")],
    "$_NMUX_": [("mux", "ABS", "~1"), ("not", ["~1"], "Y")],
    "$_AOI3_": [("and", "AB", "~1"), ("nor", ["~1", "C"], "Y")],
    "$_OAI3_": [("or", "AB", "~1"), ("nand", ["~1", "C"], "Y")],
    "$_AOI4_": [("and", "AB", "~1"), ("and", "CD", "~2"), ("nor", ["~1", "~2"], "Y")],
    "$_OAI4_": [("or", "AB", "~1"), ("or", "CD", "~2"), ("nand", ["~1", "~2"], "Y")],
}


def _flip_flop_kind(t):
    """For a Yosys flip-flop cell type: (clock edge, enable polarity or None, reset polarity or
    None, reset value or None, enable over reset). None if it is not a synchronous one."""
    import re
    m = re.fullmatch(r"\$_DFF_([PN])_", t)
    if m:
        return m.group(1), None, None, None, False
    m = re.fullmatch(r"\$_DFFE_([PN])([PN])_", t)
    if m:
        return m.group(1), m.group(2), None, None, False
    m = re.fullmatch(r"\$_SDFF_([PN])([PN])([01])_", t)
    if m:
        return m.group(1), None, m.group(2), m.group(3), False
    m = re.fullmatch(r"\$_SDFF(C?)E_([PN])([PN])([01])([PN])_", t)
    if m:
        return m.group(2), m.group(5), m.group(3), m.group(4), m.group(1) == "C"
    return None


def logic_schematic_from_yosys(path, *, module=None, max_fanout=None) -> dict:
    """A ``logic-schematic`` certificate from a Yosys JSON netlist (``write_json`` after
    ``synth``; ``abc -g AND,NAND,OR,NOR,XOR,XNOR,MUX`` keeps the gates simple).

    Read: the gate cells of Yosys's internal library (``$_AND_``, ``$_MUX_``, ``$_AOI3_``, …,
    each turned into gates of the certificate), constant bits ``0`` and ``1``, and flip-flops
    with one clock: ``$_DFF_P_``, with enable (``$_DFFE_PP_``), with synchronous reset
    (``$_SDFF_PP0_``) or both (``$_SDFFE_PP0P_``, ``$_SDFFCE_PP0P_``). Enable and reset become
    a multiplexer and gates in front of a plain D flip-flop. The clock port is left out of the
    inputs. Refused, with the reason: asynchronous resets, latches, several clocks or both
    clock edges, a clock that also feeds gates, undefined bits (``x``, ``z``), other cells.

    Ports of one bit are named after the port; wider ports get ``name[i]``; inner nets
    ``n<bit>``; nets made for enables, resets and constants are named after their cell."""
    with open(path, encoding="utf-8") as fh:
        data = json.load(fh)
    mods = data["modules"]
    name = module or next(iter(mods))
    mod = mods[name]
    net = {}
    inputs, outputs, gates, ffs = [], [], [], []
    for pname, port in mod["ports"].items():
        bits = port["bits"]
        for i, b in enumerate(bits):
            if port["direction"] == "input" and not isinstance(b, str):
                net[b] = pname if len(bits) == 1 else f"{pname}[{i}]"
    for pname, port in mod["ports"].items():
        bits = port["bits"]
        for i, b in enumerate(bits):
            if port["direction"] == "output" and not isinstance(b, str):
                net.setdefault(b, pname if len(bits) == 1 else f"{pname}[{i}]")
    consts = {}

    def const(v):
        if v not in consts:
            consts[v] = f"const{v}"
            gates.append((f"const{v}", "one" if v == "1" else "zero", [], consts[v]))
        return consts[v]

    def nm(bits, where):
        (b,) = bits
        if isinstance(b, str):
            if b in ("0", "1"):
                return const(b)
            raise ValueError(f"{where}: undefined bit {b!r} is not supported")
        return net.setdefault(b, f"n{b}")
    clocks = set()
    for cname, cell in mod["cells"].items():
        t, con = cell["type"], cell["connections"]
        if t in _YOSYS_GATES:
            fresh = lambda k: f"{cname}/{k}"
            for gt, ins, out in _YOSYS_GATES[t]:
                pins = [fresh(p) if p.startswith("~") else nm(con[p], cname) for p in ins]
                gates.append((cname if out == "Y" else fresh(out), gt, pins,
                              nm(con["Y"], cname) if out == "Y" else fresh(out)))
            continue
        kind = _flip_flop_kind(t)
        if kind is None:
            raise ValueError(f"cell {cname}: type {t} is not supported (asynchronous resets, "
                             "latches and other cells are not covered)")
        edge, en, rp, rv, enable_first = kind
        clocks.add((nm(con["C"], cname), edge))
        q, d = nm(con["Q"], cname), nm(con["D"], cname)

        def mux(a, b, sel, pol, tag):
            out = f"{cname}/{tag}"
            gates.append((out, "mux", [a, b, sel] if pol == "P" else [b, a, sel], out))
            return out
        if enable_first and en:
            d = mux(q, mux(d, const(rv), nm(con["R"], cname), rp, "reset"),
                    nm(con["E"], cname), en, "enable")
        else:
            if en:
                d = mux(q, d, nm(con["E"], cname), en, "enable")
            if rp:
                d = mux(d, const(rv), nm(con["R"], cname), rp, "reset")
        ffs.append((cname, d, q))
    if len(clocks) > 1:
        raise ValueError(f"several clocks or clock edges {sorted(clocks)}: only one clock is "
                         "covered")
    clock = next(iter(clocks))[0] if clocks else None
    if clock is not None and any(clock in g[2] for g in gates):
        raise ValueError(f"the clock {clock} also feeds gates: not covered")
    for pname, port in mod["ports"].items():
        bits = port["bits"]
        for i, b in enumerate(bits):
            label = pname if len(bits) == 1 else f"{pname}[{i}]"
            if port["direction"] == "input":
                if isinstance(b, str):
                    raise ValueError(f"port {label}: a constant input")
                if net[b] != clock:
                    inputs.append(net[b])
            elif port["direction"] == "output":
                outputs.append(nm([b], f"port {label}"))
            else:
                raise ValueError(f"port {label}: inout ports are not supported")
    cert = logic_schematic_certificate(inputs=inputs, outputs=outputs, gates=gates,
                                       flip_flops=ffs, max_fanout=max_fanout,
                                       source=f"{path} (Yosys JSON, module {name})")
    if clock is not None:
        cert["source"] += f", clock {clock}"
    return cert


# ---------------------------------------------------------------- model-references

def model_references_certificate(*, elements, host_types=None, source=None) -> dict:
    """A ``model-references`` certificate from the elements of a building model.

    ``elements``: dicts with ``id``, ``type`` (an element of type ``"storey"`` is a storey) and
    optionally ``storey``, ``host`` (the element that hosts it: a door's wall), ``structural``,
    ``foundation`` and ``supportedBy`` (a list of ids). ``host_types``: the types that can host
    (any type but ``storey`` if None). An element may also have a ``box``: ``(lo, hi)``, its
    lowest and highest corners ``(x, y, z)``. The checker proves that every reference holds,
    that every structural element has a load path to a foundation, and, where boxes are given,
    that every support and every host touches what it carries."""
    cert = {"kind": "model-references"}
    if source is not None:
        cert["source"] = source
    if host_types is not None:
        cert["hostTypes"] = list(host_types)
    out = []
    for e in elements:
        d = dict(e)
        if "box" in d:
            b = d["box"]
            lo, hi = (b["lo"], b["hi"]) if isinstance(b, dict) else b
            d["box"] = {"lo": [_rat(v) for v in lo], "hi": [_rat(v) for v in hi]}
        out.append(d)
    cert["elements"] = out
    return cert


def model_references_from_ifc(path, *, supports=None, host_types=None, boxes=None) -> dict:
    """A ``model-references`` certificate from an IFC file (needs the optional package
    ``ifcopenshell``).

    Read from the file: the storeys (``IfcBuildingStorey``), which storey holds each element
    (``IfcRelContainedInSpatialStructure``), the host of each door or window (the element whose
    opening it fills: ``IfcRelFillsElement`` and ``IfcRelVoidsElement``), load-bearing elements
    (the ``LoadBearing`` property of the common property set) and foundations (``IfcFooting``,
    ``IfcPile``, which count as load-bearing). An element's id is its ``Name`` when the names
    are unique, else its ``GlobalId``; its type is the IFC class without ``Ifc``, in lower case
    (``IfcBuildingStorey`` becomes ``storey``).

    IFC files seldom record which element carries which: give ``supports`` as a mapping from an
    element id to the ids that support it (from the structural model or a table). ``boxes``
    (optional) maps an element id to its bounding box ``(lo, hi)``."""
    try:
        import ifcopenshell
        import ifcopenshell.util.element as ifc_element
    except ImportError as err:          # optional dependency
        raise ImportError("model_references_from_ifc needs the package ifcopenshell "
                          "(pip install ifcopenshell)") from err
    f = ifcopenshell.open(str(path))
    items = list(f.by_type("IfcBuildingStorey")) + [
        e for e in f.by_type("IfcElement") if not e.is_a("IfcOpeningElement")]
    names = [e.Name for e in items]
    unique = all(names) and len(set(names)) == len(names)

    def ident(e):
        return e.Name if unique else e.GlobalId

    def kind(e):
        t = e.is_a()[3:].lower()
        return "storey" if t == "buildingstorey" else t.removesuffix("standardcase")
    storey_of = {}
    for rel in f.by_type("IfcRelContainedInSpatialStructure"):
        if rel.RelatingStructure.is_a("IfcBuildingStorey"):
            for e in rel.RelatedElements:
                storey_of[e.id()] = ident(rel.RelatingStructure)
    wall_of_opening = {rel.RelatedOpeningElement.id(): rel.RelatingBuildingElement
                       for rel in f.by_type("IfcRelVoidsElement")}
    host_of = {}
    for rel in f.by_type("IfcRelFillsElement"):
        wall = wall_of_opening.get(rel.RelatingOpeningElement.id())
        if wall is not None:
            host_of[rel.RelatedBuildingElement.id()] = ident(wall)
    supports = supports or {}
    elements = []
    for e in items:
        d = {"id": ident(e), "type": kind(e)}
        if e.id() in storey_of:
            d["storey"] = storey_of[e.id()]
        if e.id() in host_of:
            d["host"] = host_of[e.id()]
        found = e.is_a("IfcFooting") or e.is_a("IfcPile")
        bearing = any(p.get("LoadBearing") is True
                      for p in ifc_element.get_psets(e).values()) if not e.is_a(
                          "IfcBuildingStorey") else False
        if found or bearing:
            d["structural"] = True
        if found:
            d["foundation"] = True
        if d["id"] in supports:
            d["supportedBy"] = list(supports[d["id"]])
        if boxes and d["id"] in boxes:
            d["box"] = boxes[d["id"]]
        elements.append(d)
    return model_references_certificate(elements=elements, host_types=host_types,
                                        source=f"{path} (IFC {f.schema})")

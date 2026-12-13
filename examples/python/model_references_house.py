#!/usr/bin/env python3
"""Do the references in this building model hold together, and does every load reach the
ground?

A small two-storey frame: four footings F1–F4 carry four columns C1–C4 on the ground floor;
beams B1 and B2 sit on the columns and carry the first-floor slab S1; two upper columns C5 and
C6 stand on the beams. Walls W1 (ground floor) and W2 (first floor) are not load-bearing; door
D1 sits in W1, window N1 in W2.

Proved: every reference points to an element that exists and has the right kind; each door or
window is on the same storey as its wall; only structural elements carry others; every
structural element rests, step by step, on a footing. From the bounding boxes: every support
touches what it carries, and every door or window touches its wall.

Refused, each with the reason an engineer would give:
* a door that refers to a storey missing from the model;
* the window placed on the ground floor while its wall is on the first floor;
* beam B2 resting on the partition W1, which is not load-bearing;
* two beams that only rest on each other: no load path to a foundation;
* column C5 that rests on nothing at all;
* column C5 said to rest on beam B1, but drawn 0.1 m above it: their boxes do not touch.

When `ifcopenshell` is installed, the model is also written to an IFC file and read back.

The model is made up for the example. This says nothing about a real building or its safety.

Usage:
    python3 model_references_house.py            # build, check, print a summary
    python3 model_references_house.py --write    # also refresh examples/certificates/

Topic: Heating, buildings and comfort
"""

from __future__ import annotations

import json
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, model_references_certificate,
                         model_references_from_ifc)

HOST_TYPES = ["wall", "slab"]


def _box(x0, x1, y0, y1, z0, z1):
    """A box from its ranges along x, y and z (numbers or decimal strings)."""
    return ((x0, y0, z0), (x1, y1, z1))


def _at(c, half):
    """The range from c - half to c + half, exactly."""
    return str(Fraction(c) - Fraction(half)), str(Fraction(c) + Fraction(half))


# Bounding boxes in m. Ground-floor columns at x = 0 or 6 and y = 0 or 4, 0.3 m square;
# footings 1 m square and 1 m deep; beams and slab on top of the columns, at 3 m.
CORNERS = {1: (0, 0), 2: (6, 0), 3: (0, 4), 4: (6, 4)}
BOXES = {
    **{f"F{i}": _box(*_at(x, "0.5"), *_at(y, "0.5"), -1, 0) for i, (x, y) in CORNERS.items()},
    **{f"C{i}": _box(*_at(x, "0.15"), *_at(y, "0.15"), 0, 3) for i, (x, y) in CORNERS.items()},
    "B1": _box("-0.15", "6.15", "-0.15", "0.15", 3, "3.5"),
    "B2": _box("-0.15", "6.15", "3.85", "4.15", 3, "3.5"),
    "S1": _box("-0.15", "6.15", "-0.15", "4.15", "3.5", "3.7"),
    "C5": _box("2.85", "3.15", "-0.15", "0.15", "3.5", 6),
    "C6": _box("2.85", "3.15", "3.85", "4.15", "3.5", 6),
    "W1": _box(0, 6, "-0.1", "0.1", 0, 3),
    "W2": _box(0, 6, "3.9", "4.1", "3.7", "6.5"),
    "D1": _box(2, 3, "-0.1", "0.1", 0, "2.1"),
    "N1": _box(2, 3, "3.9", "4.1", "4.5", "5.5"),
}


def el(eid, kind, storey=None, *, structural=False, foundation=False, on=(), host=None,
       box=None):
    """An element of the model, with its box from BOXES unless one is given."""
    d = {"id": eid, "type": kind}
    box = box if box is not None else BOXES.get(eid)
    if box:
        d["box"] = box
    if storey:
        d["storey"] = storey
    if host:
        d["host"] = host
    if structural or foundation:
        d["structural"] = True
    if foundation:
        d["foundation"] = True
    if on:
        d["supportedBy"] = list(on)
    return d


ELEMENTS = ([el("L0", "storey"), el("L1", "storey")] +
            [el(f"F{i}", "footing", "L0", foundation=True) for i in range(1, 5)] +
            [el(f"C{i}", "column", "L0", structural=True, on=[f"F{i}"]) for i in range(1, 5)] +
            [el("B1", "beam", "L1", structural=True, on=["C1", "C2"]),
             el("B2", "beam", "L1", structural=True, on=["C3", "C4"]),
             el("S1", "slab", "L1", structural=True, on=["B1", "B2"]),
             el("C5", "column", "L1", structural=True, on=["B1"]),
             el("C6", "column", "L1", structural=True, on=["B2"]),
             el("W1", "wall", "L0"), el("W2", "wall", "L1"),
             el("D1", "door", "L0", host="W1"), el("N1", "window", "L1", host="W2")])


def model(elements=ELEMENTS):
    """The certificate for these elements."""
    return model_references_certificate(elements=elements, host_types=HOST_TYPES)


def swap(elements, eid, new):
    """The elements with ``eid`` replaced by ``new``."""
    return [new if e["id"] == eid else e for e in elements]


def write_ifc(elements, path):
    """Write the elements to an IFC file with ifcopenshell (storeys, containment, the openings
    the doors and windows fill, LoadBearing); returns the supports, which IFC does not keep."""
    import ifcopenshell.api
    f = ifcopenshell.api.run("project.create_file", version="IFC4")
    project = ifcopenshell.api.run("root.create_entity", f, ifc_class="IfcProject", name="House")
    site = ifcopenshell.api.run("root.create_entity", f, ifc_class="IfcSite", name="Site")
    building = ifcopenshell.api.run("root.create_entity", f, ifc_class="IfcBuilding",
                                    name="Building")
    ifcopenshell.api.run("aggregate.assign_object", f, relating_object=project,
                         products=[site])
    ifcopenshell.api.run("aggregate.assign_object", f, relating_object=site,
                         products=[building])
    cls = {"storey": "IfcBuildingStorey", "footing": "IfcFooting", "column": "IfcColumn",
           "beam": "IfcBeam", "slab": "IfcSlab", "wall": "IfcWall", "door": "IfcDoor",
           "window": "IfcWindow"}
    made = {}
    for e in elements:
        made[e["id"]] = ifcopenshell.api.run("root.create_entity", f, ifc_class=cls[e["type"]],
                                             name=e["id"])
    storeys = [made[e["id"]] for e in elements if e["type"] == "storey"]
    ifcopenshell.api.run("aggregate.assign_object", f, relating_object=building,
                         products=storeys)
    for e in elements:
        x = made[e["id"]]
        if "storey" in e:
            ifcopenshell.api.run("spatial.assign_container", f,
                                 relating_structure=made[e["storey"]], products=[x])
        if e["type"] in ("column", "beam", "slab", "wall"):
            pset = ifcopenshell.api.run("pset.add_pset", f, product=x,
                                        name=f"Pset_{cls[e['type']][3:]}Common")
            ifcopenshell.api.run("pset.edit_pset", f, pset=pset,
                                 properties={"LoadBearing": bool(e.get("structural"))})
        if "host" in e:
            opening = ifcopenshell.api.run("root.create_entity", f,
                                           ifc_class="IfcOpeningElement")
            ifcopenshell.api.run("feature.add_feature", f, feature=opening,
                                 element=made[e["host"]])
            ifcopenshell.api.run("feature.add_filling", f, opening=opening, element=x)
    f.write(str(path))
    return {e["id"]: e["supportedBy"] for e in elements if "supportedBy" in e}


def from_ifc():
    """The model written to IFC and read back (None when ifcopenshell is missing)."""
    try:
        import ifcopenshell  # noqa: F401
    except ImportError:
        return None
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "house.ifc"
        supports = write_ifc(ELEMENTS, path)
        boxes = {e["id"]: e["box"] for e in ELEMENTS if "box" in e}
        c = model_references_from_ifc(path, supports=supports, host_types=HOST_TYPES,
                                      boxes=boxes)
    c["source"] = "house.ifc (IFC4, written by this example)"
    return c


GOOD = {"model_references_frame": model()}
BAD = {
    "model_references_frame_missing_storey": model(swap(ELEMENTS, "D1",
                                                        el("D1", "door", "L2", host="W1"))),
    "model_references_frame_window_wrong_storey": model(swap(ELEMENTS, "N1",
                                                             el("N1", "window", "L0",
                                                                host="W2"))),
    "model_references_frame_on_partition": model(swap(ELEMENTS, "B2",
                                                      el("B2", "beam", "L1", structural=True,
                                                         on=["W1"]))),
    "model_references_frame_beams_on_each_other": model(
        swap(swap(ELEMENTS, "B1", el("B1", "beam", "L1", structural=True, on=["B2"], box=())),
             "B2", el("B2", "beam", "L1", structural=True, on=["B1"], box=()))),
    "model_references_frame_floating_column": model(swap(ELEMENTS, "C5",
                                                         el("C5", "column", "L1",
                                                            structural=True))),
    "model_references_frame_column_above_beam": model(swap(ELEMENTS, "C5", el(
        "C5", "column", "L1", structural=True, on=["B1"],
        box=_box("2.85", "3.15", "-0.15", "0.15", "3.6", 6)))),
}


def main() -> int:
    good = dict(GOOD)
    ifc = from_ifc()
    if ifc is None:
        print("(ifcopenshell not installed: the IFC round trip is skipped)")
    else:
        same = ({e["id"]: e for e in ifc["elements"]} ==
                {e["id"]: e for e in GOOD["model_references_frame"]["elements"]})
        print("IFC round trip gives the same elements:", same)
        if not same:
            return 1
        good["model_references_frame_ifc"] = ifc
    results = check(list(good.values()) + list(BAD.values()))
    names = list(good) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", GOOD), ("invalid", BAD)):
            for name, c in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

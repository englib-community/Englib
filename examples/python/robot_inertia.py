#!/usr/bin/env python3
"""Can a real body have the masses and inertias in this robot description? Invented data.

A simulation, a controller and a collision detector all use the inertia of each link. Wrong values
are easy to get: from a CAD export in other units, or from a fit to measured torques, which knows
nothing about bodies. The simulation then drifts or explodes, and nobody knows why.

Cases:
* ``by design``: the values of solid aluminium tubes: a body can have them;
* ``exported in mm``: kg mm² written where kg m² belongs: the mass would have to reach far outside
  the link;
* ``fitted``: values fitted to noisy torques: one moment is more than the sum of the other two, which
  no body can have.

Usage:
    python3 robot_inertia.py            # build, check, print a summary
    python3 robot_inertia.py --write    # also refresh examples/certificates/

Question: Are the masses and inertias in my robot model possible?
Topic: Robots
"""

from __future__ import annotations

import json
import sys

from englib_cert import ENGLIB_HOME, check, links_from_urdf, robot_inertia_certificate

#: name, mass (kg), length (m), radius (m)
TUBES = [("upper arm", 3.2, 0.42, 0.06), ("forearm", 2.1, 0.38, 0.05), ("hand", 0.6, 0.12, 0.04)]


def description(factor=1.0) -> str:
    """The robot as a URDF file, its inertias multiplied by ``factor``."""
    links = []
    for name, mass, length, radius in TUBES:
        across = factor * mass * (3 * radius ** 2 + length ** 2) / 12
        along = factor * mass * radius ** 2 / 2
        origin = f'<origin xyz="0 0 {length / 2}"/>'
        links.append(
            f'<link name="{name}"><inertial>{origin}<mass value="{mass}"/>'
            f'<inertia ixx="{across:.9g}" iyy="{across:.9g}" izz="{along:.9g}" ixy="0" ixz="0" '
            f'iyz="0"/></inertial><collision>{origin}<geometry><cylinder length="{length}" '
            f'radius="{radius}"/></geometry></collision></link>')
    return f'<robot name="arm">{"".join(links)}</robot>'


def main() -> int:
    design = links_from_urdf(description())
    fitted = [dict(link) for link in design]
    fitted[1]["inertia"] = {"xx": 0.0262, "yy": 0.0217, "zz": 0.0031, "xy": 0.0004}
    cases = {"by design": design, "exported in mm": links_from_urdf(description(1e6)),
             "fitted": fitted}
    certs = {name: robot_inertia_certificate(links) for name, links in cases.items()}
    results = check(list(certs.values()))
    for name, result in zip(certs, results):
        print(f"{name:15} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for file, name in (("valid_robot_inertia", "by design"),
                           ("invalid_robot_inertia_units", "exported in mm"),
                           ("invalid_robot_inertia_fitted", "fitted")):
            (path / f"{file}.json").write_text(json.dumps(certs[name], indent=1) + "\n")
    return 0 if [r.ok for r in results] == [True, False, False] else 1


if __name__ == "__main__":
    sys.exit(main())

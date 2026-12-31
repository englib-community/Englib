#!/usr/bin/env python3
"""Check the layout and layering of Englib (see docs/organization.md).

Layout: every top-level folder of ``Englib/`` is either a layer (``Core``,
``Cert``) or the folder of a group of docs/classification.json. Every module of
a domain has one field in that file, and the field belongs to its group.

Layering (on the ``import Englib.*`` lines of every module):

* ``Run`` (the run-time foundations of the checker: JSON) imports ``Run`` only, and any module may
  import it;
* ``Core`` imports ``Core`` only;
* a domain imports ``Core`` and modules of the same domain only (shared
  material moves to ``Core`` when a second domain needs it);
* ``Cert/<path>`` checks modules under ``<path>``: it imports ``Cert.Basic``,
  ``Cert.Fields`` (the generated table of fields, for a kind that holds other certificates),
  checkers of the same domain or of ``Core`` (``Cert.Core``), ``Core`` and any domain; ``Cert.Check`` (the
  command-line checker) and ``Cert.Registry`` (its generated list of kinds) import every checker;
* nothing outside ``Cert`` imports ``Cert``; ``Englib.lean`` is exempt.

Also checks that ``Cert/`` mirrors the source tree: each folder under
``Cert/`` (other than ``Basic``) exists outside ``Cert/``, or is the folder of a checker
(``Cert/a/X/`` next to ``Cert/a/X.lean``, for the theorems that need Mathlib).

Light modules (see ``light.py``): ``Englib.Cert.Basic``, ``Englib.Cert.Driver``,
``Englib.Cert.Registry`` (so every checker module), ``Englib.Cert.Check`` and every ``Run``
module but ``Run.Deriving`` (imported with ``meta import``) import, through their whole import
closure, only ``Init``, ``Std`` and Englib modules that do the same.

Usage: python3 scripts/check_layers.py   (exit status 1 on a violation)
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from light import heavy_reason
from module_fields import module_fields

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "Englib"

#: Groups and fields: docs/classification.json; each module's field: its own docstring.
CLASSES = json.loads((ROOT / "docs" / "classification.json").read_text(encoding="utf-8"))
FIELDS = module_fields()

#: Domains: folder -> (code, name) of the group.
DOMAINS = {g["folder"]: (code, g["name"]) for code, g in CLASSES["groups"].items()}
LAYERS = {"Core", "Cert", "Run"}

IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+Englib\.([\w.]+)", re.M)


def main() -> int:
    errors: list[str] = []
    for d in sorted(p.name for p in LIB.iterdir() if p.is_dir()):
        if d not in DOMAINS and d not in LAYERS:
            errors.append(f"Englib/{d}/: unknown top-level folder; register its group in "
                          "docs/classification.json")
    for f in sorted(LIB.rglob("*.lean")):
        rel = f.relative_to(LIB).with_suffix("").parts
        mod = "Englib." + ".".join(rel)
        top = rel[0]
        for imp in IMPORT.findall(f.read_text(encoding="utf-8")):
            it = imp.split(".")[0]
            ok = (
                it == "Run"
                or (top == "Core" and it == "Core")
                or (top in DOMAINS and it in ("Core", top))
                or (top == "Cert" and (it != "Cert" or imp in ("Cert.Basic", "Cert.Fields")
                                       or imp.split(".")[1] in (rel[1], "Core")))
                or (mod in ("Englib.Cert.Check", "Englib.Cert.Registry", "Englib.Cert.Driver",
                            "Englib.Cert.Arrays")
                    and it == "Cert")
            )
            if not ok:
                errors.append(f"{mod} imports Englib.{imp}: not allowed by the layering")
        if top == "Cert" and len(rel) > 2:
            mirror = LIB.joinpath(*rel[1:-1])
            checker = LIB.joinpath(*rel[:-1]).with_suffix(".lean")
            if not mirror.is_dir() and not checker.is_file():
                errors.append(f"{mod}: Cert/ must mirror the source tree, but "
                              f"Englib/{'/'.join(rel[1:-1])}/ does not exist")
    modules = {".".join(f.relative_to(LIB).with_suffix("").parts) for f in LIB.rglob("*.lean")}
    for m in sorted(modules):
        if m.split(".")[0] in DOMAINS:
            code = FIELDS.get(m)
            if code is None:
                errors.append(f"Englib.{m} has no field: end its docstring with "
                              "\"## Field\\n\\nANZSRC 2020 `<6-digit code>`\"")
            elif (code not in CLASSES["groups"][code[:4]]["fields"]
                  or CLASSES["groups"][code[:4]]["folder"] != m.split(".")[0]):
                errors.append(f"Englib.{m}: field {code} does not belong to its folder")
    for m in sorted(set(FIELDS) - modules):
        errors.append(f"Englib.{m}: states a field but is not a domain module")
    must_be_light = ["Cert.Basic", "Cert.Driver", "Cert.Registry", "Cert.Check"] + sorted(
        m for m in modules if m.startswith("Run.") and m != "Run.Deriving")
    for m in must_be_light:
        why = heavy_reason("Englib." + m)
        if why:
            errors.append(f"Englib.{m} must import only Init, Std and light modules: {why}")
    for e in errors:
        print(e)
    if not errors:
        print(f"layers: OK ({sum(1 for _ in LIB.rglob('*.lean'))} modules; domains "
              + ", ".join(f"{d} ({DOMAINS[d][0]})" for d in sorted(DOMAINS)
                          if (LIB / d).is_dir()) + ")")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())

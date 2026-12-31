#!/usr/bin/env python3
"""What each certificate kind validates, from docs/validation.json.

    python3 scripts/validation.py           # rewrite the generated files
    python3 scripts/validation.py --check   # fail if one is out of date, or a rule is broken

`docs/validation.json` gives each kind a class:

* `proof`: the claim is a mathematical fact about the data (stability, balance, a grammar, a bound
  on rounding). There is no model to validate; the model is the data.
* `law`: the arithmetic of a closed formula of physics or finance, with the assumptions of the
  formula written in its documentation. The numbers are inputs to a law, not measurements.
* `empirical`: the formula uses numbers that were measured or fitted (a friction, a coefficient
  of a correlation). With `range`, the certificate may carry a `validity` block (the tests that
  measured them) and the checker refuses a value outside the tests; `range` lists the fields
  that the block must cover. Without `range`, no range is checked yet.
* `compliance`: the claim is that a case meets a cited rule; the rule is data.
* `validated`: the kind has its own tests and range (`Core.Validity`).

It writes docs/validation.md, Englib/Cert/Range/Required.lean (the `range` lists, read by the
checker) and the property `validity` in the schema of each kind that has a `range`. It also
refuses a kind that has no class, a class that is unknown, and a `range` field that is not a
fraction of the kind's schema.
"""
from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCHEMAS = ROOT / "schemas"
DATA = ROOT / "docs" / "validation.json"
PAGE = ROOT / "docs" / "validation.md"
LEAN = ROOT / "Englib" / "Cert" / "Range" / "Required.lean"
SKIP = ("common.", "englib-certificate.", "stored-proof.")
CLASSES = {
    "validated": "has its own tests and range of validity, and refuses use outside it",
    "empirical": "uses measured or fitted numbers; `range` says which ones a `validity` block "
                 "must cover",
    "law": "the arithmetic of a closed formula, with its assumptions in the documentation",
    "compliance": "a case meets a cited rule; the rule is data",
    "proof": "a mathematical fact about the data; there is no model to validate",
}
KINDS_DOCS = ROOT / "docs" / "kinds"
BEGIN, END = "<!-- validity -->", "<!-- /validity -->"
REF = {"$ref": "common.schema.json#/$defs/validity"}


def kinds() -> list[str]:
    """The kinds that have a schema."""
    files = SCHEMAS.glob("*.schema.json")
    return sorted(f.name[:-12] for f in files if not f.name.startswith(SKIP))


def kind_page(kind: str) -> Path | None:
    """The page of docs/kinds/ that has the row of a kind."""
    for f in sorted(KINDS_DOCS.glob("*.md")):
        if f'| `"{kind}"` |' in f.read_text():
            return f
    return None


def block(kind: str, fields: list[str], conditions: list[str]) -> str:
    """The paragraph on the range of validity, for the page of a kind."""
    names = ", ".join(f"`{f}`" for f in fields)
    extra = (" The block must also state the conditions " +
             ", ".join(f"`{c}`" for c in conditions) + " (`conditions`: where they were measured). "
             if conditions else " ")
    return (f"{BEGIN}\n**Range of validity** (`{kind}`). The numbers {names} are measured or "
            "fitted. The certificate may carry a `validity` block, the tests that measured them "
            "(`with_validity` in Python); the checker then refuses it if one of them lies "
            "outside the span of the tests, and `--require-range` refuses a certificate "
            "without one." + extra.rstrip() + " See [what each kind validates](../validation.md).\n"
            + END + "\n")


def with_block(text: str, new: str | None) -> str:
    """A page with the paragraph replaced, added at the end, or removed (`new` is None)."""
    if BEGIN in text:
        head, rest = text.split(BEGIN, 1)
        tail = rest.split(END, 1)[1].lstrip("\n")
        text = head.rstrip("\n") + ("\n\n" + tail if tail else "\n")
    if new is None:
        return text
    return text.rstrip("\n") + "\n\n" + new


def lean(ranged: dict[str, tuple[list[str], list[str]]]) -> str:
    """The text of Englib/Cert/Range/Required.lean."""
    out = ["/-", "Copyright (c) 2026 Alter Ego Engineering. All rights reserved.",
           "Released under Apache 2.0 license as described in the file LICENSE.",
           "Authors: Luca Dall'Olio", "-/", "module", "", "/-!",
           "# The fields that the range of validity of a kind must cover", "",
           "Generated from `docs/validation.json` by `scripts/validation.py`; do not edit.", "",
           "-/", "", "@[expose] public section", "",
           "namespace Englib.Cert.Range", "",
           "/-- For each kind with a range of validity: the fields of its certificate whose values",
           "the tests must cover, and the conditions (such as a temperature) that the block must",
           "state. A kind that is not here accepts no `validity` block. -/",
           "def required : List (String × List String × List String) := ["]
    items = sorted(ranged.items())
    for i, (k, fs) in enumerate(items):
        names = ", ".join(f'"{f}"' for f in fs[0])
        conds = ", ".join(f'"{c}"' for c in fs[1])
        text = f'  ("{k}", [{names}], [{conds}])'
        out.append(text + ("," if i < len(items) - 1 else "]"))
    out += ["", "end Englib.Cert.Range", ""]
    return "\n".join(out)


def page(data: dict[str, dict]) -> str:
    """The text of docs/validation.md."""
    count = Counter(v["class"] for v in data.values())
    ranged = sum(1 for v in data.values() if v.get("range"))
    emp = sorted(k for k, v in data.items() if v["class"] == "empirical")
    lines = ["# What each kind validates", "",
             "Generated from `docs/validation.json` by `scripts/validation.py`; do not edit.", "",
             "A certificate proves a claim about a model. For some kinds the model is only "
             "arithmetic (a formula applied to numbers), for others it rests on numbers that "
             "someone measured. The first is exact; the second holds **only where the "
             "measurements were made**. This page says which is which.", "",
             "| Class | Kinds | Meaning |", "|---|---|---|"]
    for c, text in CLASSES.items():
        lines.append(f"| `{c}` | {count[c]} | {text} |")
    lines += ["",
              "## Range of validity for measured numbers", "",
              f"{ranged} of the {len(emp)} empirical kinds can carry a `validity` block, and "
              "the checker then refuses a certificate whose measured numbers lie outside the "
              "tests. Example (a car on a wet road; the friction was measured at speeds from 8 "
              "to 25 m/s and decelerations from 4 to 6 m/s²):", "",
              "```json", "{", '  "kind": "braking", "speed": 14, "reaction": 1.5, "slowing": 5, '
              '"distance": 45,', '  "validity": {',
              '    "fields": ["speed", "slowing", "reaction"],',
              '    "tests": [{"speed": 8, "slowing": 4, "reaction": 1}, '
              '{"speed": 25, "slowing": 6, "reaction": 2}]', "  }", "}", "```", "",
              "* The range is **computed from the tests** (the lowest and the highest value of "
              "each field), never declared.",
              "* The fields must include every one listed below for the kind: leaving out the "
              "awkward one is refused.",
              "* A field may be a list (the coefficients of the surfaces of a site): every number of "
              "it must lie in the span of the tests. A kind may also need a **condition** that "
              "the certificate does not contain, such as the temperature of an equilibrium "
              "constant: the block states it in `conditions`, and it is checked in the same way.",
              "* A certificate of such a kind without a `validity` block is still accepted, "
              "and the checker reports `\"validity\": \"none\"`; with `--require-range` it is "
              "refused.",
              "* The range is a box, one field at a time (`Core.Validity`): an unusual "
              "combination of usual values is not detected. What the tests measured, and whether "
              "they were done well, is evidence that stays with the person who made them.", ""]
    for c in CLASSES:
        names = sorted(k for k, v in data.items() if v["class"] == c)
        lines += [f"## `{c}` ({len(names)})", "", CLASSES[c][0].upper() + CLASSES[c][1:] + ".", ""]
        if c == "empirical":
            lines += ["| Kind | Fields that the `validity` block must cover |", "|---|---|"]
            for k in names:
                r = data[k].get("range")
                cell = ", ".join(f"`{f}`" for f in r) if r else "*not chosen yet*"
                if data[k].get("conditions"):
                    cell += "; conditions " + ", ".join(f"`{c}`" for c in data[k]["conditions"])
                lines.append(f"| `{k}` | {cell} |")
        else:
            lines.append(", ".join(f"`{k}`" for k in names))
        lines.append("")
    return "\n".join(lines)


def main() -> int:
    """Checks and writes; returns 1 if --check finds something out of date."""
    check = "--check" in sys.argv
    data = json.loads(DATA.read_text())["kinds"]
    problems = []
    names = kinds()
    for k in names:
        if k not in data:
            problems.append(f"{k}: no class in docs/validation.json")
    for k, v in data.items():
        if k not in names:
            problems.append(f"{k}: in docs/validation.json but has no schema")
            continue
        if v["class"] not in CLASSES:
            problems.append(f"{k}: unknown class {v['class']!r}")
        if v.get("range") and v["class"] != "empirical":
            problems.append(f"{k}: only an empirical kind has a range")
        props = json.loads((SCHEMAS / f"{k}.schema.json").read_text())["properties"]
        for f in v.get("range", []):
            p = props.get(f, {})
            if not str(p.get("$ref", "")).endswith(("/rat", "/vector")) and p.get("type") != "array":
                problems.append(f"{k}: range field {f!r} is not a fraction or a list of its schema")
    ranged = {k: (v["range"], v.get("conditions", [])) for k, v in data.items()
              if v.get("range") and k in names}
    texts = {LEAN: lean(ranged), PAGE: page(data)}
    for k in names:
        path = SCHEMAS / f"{k}.schema.json"
        s = json.loads(path.read_text())
        has = "validity" in s["properties"]
        if (k in ranged) != has:
            if check:
                problems.append(f"{k}: the schema should {'have' if k in ranged else 'not have'} "
                                "the property validity: run python3 scripts/validation.py")
            else:
                if k in ranged:
                    s["properties"]["validity"] = REF
                else:
                    del s["properties"]["validity"]
                texts[path] = json.dumps(s, indent=2, ensure_ascii=False) + "\n"
    for k in names:
        page_ = kind_page(k)
        if page_ is None:
            continue
        old = page_.read_text()
        new = with_block(texts.get(page_, old), block(k, *ranged[k]) if k in ranged else None)
        if new != old or page_ in texts:
            texts[page_] = new
    for path, text in texts.items():
        if check:
            if not path.exists() or path.read_text() != text:
                problems.append(f"{path.relative_to(ROOT)} is out of date: run "
                                "python3 scripts/validation.py")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    for p in problems:
        print("validation:", p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())

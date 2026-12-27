#!/usr/bin/env python3
"""Keep the JSON Schemas of Englib certificates in order, and check certificates against them.

    python3 scripts/schemas.py            # rewrite the web addresses ($id) and the combined schema
    python3 scripts/schemas.py --check    # fail if anything is out of date or does not match
    python3 scripts/schemas.py --check --lean FIELDS.json
                                          # also compare with the Lean readers' fields
                                          # (FIELDS.json: output of scripts/LitFields.lean)

Every schema in schemas/ is published on the website at BASE + file name. The combined schema
englib-certificate.schema.json picks the right one from the certificate's "kind" (a certificate
without "kind" is a truss-equilibrium certificate). The check also makes sure that every kind the
checker accepts has a schema, and, when the Python package jsonschema is installed, that every
example certificate in examples/certificates/valid_*.json matches its schema.

Definitions used by several kinds (an exact fraction, a vector, a matrix, a polynomial) live once
in common.schema.json; a kind's schema refers to them as "common.schema.json#/$defs/<name>", and
the check refuses a schema that defines its own copy under the same name.

It also writes Englib/Cert/Fields.lean: the top-level fields of each kind, so that the checker
can refuse a certificate with a field it does not know (a misspelt field would otherwise be
ignored, and the proof would be about a different model than the one meant). With --lean, it
checks that each schema lists exactly the fields of the Lean structure that reads its kind.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCHEMAS = ROOT / "schemas"
BASE = "https://englib-community.github.io/Englib/schemas/"
COMBINED = "englib-certificate.schema.json"
COMMON = "common.schema.json"               # shared definitions, not a kind
#: The file of a stored proof (docs/stored-proofs.md), which is not a certificate.
STORED = "stored-proof.schema.json"
DEFAULT_KIND = "truss-equilibrium"          # certificates without "kind"
FIELDS_LEAN = ROOT / "Englib" / "Cert" / "Fields.lean"
# Kinds read with more than one Lean structure (the others match one structure exactly).
READERS = {"truss-design": ["Englib.Cert.TrussCert", "Englib.Cert.DesignLit"],
           "quantized-net-gap": ["Englib.Cert.QuantGapLit", "Englib.Cert.QuantGapGraphLit"]}
CHECK_LEAN = ROOT / "Englib" / "Cert" / "Check.lean"
LAKEFILE = ROOT / "lakefile.toml"
# The function that checks the default kind (Check.lean has no `kind == "..."` test for it).
DEFAULT_VERIFIER = "verifyJson"
VERIFIER = re.compile(r"\bverify[A-Z]\w*")


def version() -> str:
    """The version of Englib, from lakefile.toml."""
    return re.search(r'^version\s*=\s*"([^"]+)"', LAKEFILE.read_text(), re.M).group(1)


def guarantees() -> dict[str, tuple[str, str]]:
    """Each kind, the function of Englib.Cert that checks it (the first `verify...` in the
    handler that its checker module lists for it, or after the kind's test in
    Check.lean) and the type of what that function returns on success, whose
    proof fields are the theorems the verdict rests on. Tests/CheckerReport.lean checks both names
    against the compiled library."""
    src = CHECK_LEAN.read_text()
    defs = "\n".join(f.read_text() for f in sorted((ROOT / "Englib" / "Cert").rglob("*.lean")))
    found = {DEFAULT_KIND: DEFAULT_VERIFIER}
    for m in re.finditer(r'kind == "([a-z0-9-]+)"', src):
        found.setdefault(m.group(1), VERIFIER.search(src, m.end()).group(0))
    for k, v in kind_handlers().items():
        found.setdefault(k, v)
    out = {}
    for k, f in found.items():
        d = re.search(r"\bdef " + f + r"\b(.*?):=", defs, re.S)
        ty = d.group(1).split("Except String")[-1].strip() if d else "?"
        ty = re.sub(r"^\((.*)\)$", r"\1", ty)
        ty = re.sub(r"\b(Verified\w*)", r"Englib.Cert.\1", ty)
        out[k] = ("Englib.Cert." + f, ty)
    return out


def fields_lean(props: dict[str, list[str]], ver: str,
                guar: dict[str, tuple[str, str]]) -> str:
    """The Lean file with the top-level fields of each kind, the version and the guarantees."""
    lines = ["/-", "Copyright (c) 2026 Alter Ego Engineering. All rights reserved.",
             "Released under Apache 2.0 license as described in the file LICENSE.",
             "Authors: Luca Dall'Olio", "-/", "module", "", "public import Englib.Run.Json", "",
             "/-!", "# The fields of each certificate kind", "",
             "Generated from `schemas/` by `scripts/schemas.py`; do not edit. The checker uses it to",
             "refuse a certificate with a top-level field its kind does not know, for example a",
             "misspelt one, which the JSON reader would otherwise ignore. This check can only refuse",
             "a certificate; it never accepts one.", "",
             "It also holds what the report of `englib-check --report` names: the version of",
             "Englib (from `lakefile.toml`) and, for each kind, the function that checks it and",
             "the type it returns, whose proof fields are the theorems a verdict rests on.",
             "-/", "", "@[expose] public section", "",
             "open Englib.Run", "",
             "namespace Englib.Cert", "",
             "/-- The version of Englib (from `lakefile.toml`). -/",
             f'def englibVersion : String := "{ver}"', "",
             "/-- The top-level fields each kind accepts (from its JSON Schema). -/",
             "def knownFields : List (String × List String) := ["]
    items = sorted(props.items())
    for n, (k, fs) in enumerate(items):
        head = f'  ("{k}", ['
        cur = head
        parts = [f'"{f}"' for f in sorted(fs)]
        for i, part in enumerate(parts):
            piece = part + (", " if i < len(parts) - 1 else "")
            if len(cur) + len(piece.rstrip()) > 96:
                lines.append(cur.rstrip())
                cur = "    "
            cur += piece
        lines.append(cur + "])" + ("," if n < len(items) - 1 else "]"))
    lines += ["",
              "/-- The first top-level field of a certificate that its kind does not know; `none`",
              "when every field is known, or when the kind or the JSON is not recognised (those",
              "are reported elsewhere). `top`: the quick look at the top level, if already made. -/",
              "def unknownField (kind contents : String)",
              "    (top : Option (Option String × Array String) := scanTop contents) :",
              "    Option String := do",
              "  let fs ← knownFields.lookup kind",
              "  -- the field names from a quick look (no JSON tree), else from a full parse",
              "  let keys ← match top with",
              "    | some (_, ks) => some ks",
              "    | none => do",
              "      let o ← ((Json.parse contents).toOption.bind (·.getObj?.toOption))",
              "      some (o.toArray.map (·.1))",
              "  -- the first unknown one in alphabetical order (as the full parse lists them)",
              "  keys.foldl (fun acc k => if fs.contains k then acc else match acc with",
              "    | some a => if k < a then some k else some a",
              "    | none => some k) none",
              "",
              "/-- For each kind: the function that checks it and the type it returns on success",
              "(its proof fields are the theorems the verdict rests on). -/",
              "def kindGuarantees : List (String × String × String) := ["]
    gs = sorted(guar.items())
    for n, (k, (f, ty)) in enumerate(gs):
        end = "," if n < len(gs) - 1 else "]"
        one = f'  ("{k}", "{f}", "{ty}"){end}'
        if len(one) <= 100:
            lines.append(one)
        else:
            lines += [f'  ("{k}", "{f}",', f'    "{ty}"){end}']
    lines += ["", "end Englib.Cert", ""]
    return "\n".join(lines)


def kind_handlers() -> dict[str, str]:
    """Each kind that a checker module lists (`def kinds : List KindEntry`, in its section
    `namespace Englib.Cert.Kinds.<Module>`), and the first `verify...` called by its handler."""
    out = {}
    for f in sorted((ROOT / "Englib" / "Cert").rglob("*.lean")):
        src = f.read_text()
        for m in re.finditer(r'kind := "([a-z0-9-]+)", check := (\w+)', src):
            d = re.search(r"^def " + m.group(2) + r"\b", src, re.M)
            out[m.group(1)] = VERIFIER.search(src, d.end()).group(0)
    return out


def kind_files() -> dict[str, str]:
    """Each certificate kind and the file of its schema."""
    out = {}
    for f in sorted(SCHEMAS.glob("*.schema.json")):
        if f.name in (COMBINED, COMMON, STORED):
            continue
        k = json.loads(f.read_text())["properties"]["kind"]["const"]
        out[k] = f.name
    return out


def combined(kinds: dict[str, str]) -> dict:
    """The schema of any Englib certificate: the schema of its kind."""
    rules = [{"if": {"required": ["kind"], "properties": {"kind": {"const": k}}},
              "then": {"$ref": f}} for k, f in sorted(kinds.items())]
    rules.append({"if": {"not": {"required": ["kind"]}}, "then": {"$ref": kinds[DEFAULT_KIND]}})
    return {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "$id": BASE + COMBINED,
        "title": "Englib certificate (any kind)",
        "description": "Picks the schema of the certificate's kind. Structural shape only; the "
                       "Lean checker decides. See docs/certificate-format.md.",
        "type": "object",
        "properties": {"kind": {"enum": sorted(kinds)}},
        "allOf": rules,
    }


def text(obj: dict) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def main() -> int:
    check = "--check" in sys.argv
    problems = []
    kinds = kind_files()
    # 1. Web addresses.
    for f in sorted(SCHEMAS.glob("*.schema.json")):
        if f.name == COMBINED:
            continue
        s = json.loads(f.read_text())
        if s.get("$id") != BASE + f.name:
            if check:
                problems.append(f"{f.name}: $id should be {BASE + f.name}")
            else:
                s["$id"] = BASE + f.name
                f.write_text(text(s))
    # Shared definitions are referenced, never copied.
    common = set(json.loads((SCHEMAS / COMMON).read_text())["$defs"])
    for f in sorted(kinds.values()):
        s = json.loads((SCHEMAS / f).read_text())
        for n in sorted(set(s.get("$defs", {})) & common):
            problems.append(f"{f}: defines its own {n!r}; use "
                            f'"$ref": "{COMMON}#/$defs/{n}" instead')
        for r in re.findall(r'"\$ref": "([^"#]*)#', (SCHEMAS / f).read_text()):
            if r and r != COMMON:
                problems.append(f"{f}: refers to {r}; only {COMMON} may be referenced")
    # 2. The combined schema.
    want = text(combined(kinds))
    path = SCHEMAS / COMBINED
    if check:
        if not path.exists() or path.read_text() != want:
            problems.append(f"{COMBINED} is out of date: run python3 scripts/schemas.py")
    else:
        path.write_text(want)
    # The checker's list of fields.
    props = {}
    for k, f in kinds.items():
        props[k] = sorted(set(json.loads((SCHEMAS / f).read_text())["properties"]) | {"kind"})
    want_lean = fields_lean(props, version(), guarantees())
    if check:
        if not FIELDS_LEAN.exists() or FIELDS_LEAN.read_text() != want_lean:
            problems.append("Englib/Cert/Fields.lean is out of date: run python3 scripts/schemas.py")
    else:
        FIELDS_LEAN.write_text(want_lean)
    # The schemas list exactly the fields of the Lean readers.
    if "--lean" in sys.argv:
        lit = json.loads(Path(sys.argv[sys.argv.index("--lean") + 1]).read_text())
        sets = {x["name"]: set(x["fields"]) - {"kind"} for x in lit}
        for k, f in sorted(kinds.items()):
            p = set(props[k]) - {"kind"}
            if k in READERS:
                if set().union(*(sets.get(n, set()) for n in READERS[k])) != p:
                    problems.append(f"{f}: fields differ from {', '.join(READERS[k])}")
            elif not any(v == p for v in sets.values()):
                best = min(sets, key=lambda n: len(sets[n] ^ p))
                problems.append(f"{f}: no Lean reader has exactly its fields; nearest "
                                f"{best}: only in Lean {sorted(sets[best] - p)}, only in the "
                                f"schema {sorted(p - sets[best])}")
    # 3. Every kind the checker accepts has a schema.
    src = (ROOT / "Englib" / "Cert" / "Check.lean").read_text()
    accepted = set(re.findall(r'kind == "([a-z0-9-]+)"', src)) | set(kind_handlers())
    for k in sorted(accepted - set(kinds)):
        problems.append(f"kind {k}: no schema in schemas/")
    # 4. Example certificates match their schemas.
    try:
        import jsonschema
        from referencing import Registry, Resource
    except ImportError:
        print("schemas: jsonschema not installed, examples not validated")
    else:
        resources = [(BASE + f.name, Resource.from_contents(json.loads(f.read_text())))
                     for f in SCHEMAS.glob("*.schema.json")]
        if not check:
            resources.append((BASE + COMBINED, Resource.from_contents(json.loads(want))))
        registry = Registry().with_resources(resources)
        validator = jsonschema.Draft202012Validator(json.loads(want), registry=registry)
        n = 0
        for f in sorted((ROOT / "examples" / "certificates").glob("valid_*.json")):
            n += 1
            cert = json.loads(f.read_text())
            if '"sha256"' in f.read_text():
                # arrays in files beside the certificate are validated in place
                sys.path.insert(0, str(ROOT / "python"))
                from englib_cert.arrays import resolve
                cert = resolve(cert, f.parent)
            err = next(iter(validator.iter_errors(cert)), None)
            if err is not None:
                problems.append(f"{f.name}: {err.message[:120]}")
        print(f"schemas: {n} example certificates validated")
    for p in problems:
        print("schemas:", p)
    if not problems:
        print(f"schemas: OK ({len(kinds)} kinds)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Generate the table of certificate kinds in docs/certificate-format.md from docs/kinds/*.md.

    python3 scripts/kinds_index.py           # rewrite the table
    python3 scripts/kinds_index.py --check   # fail if it is out of date, or a rule is broken

Each kind is documented in a page of its own, `docs/kinds/<kind>.md` (several closely related
kinds may share one page, named after the first). A page starts with its title and a table of
the kinds it documents and what each claims:

    # Pipe network certificates

    | `kind` | Claim |
    |---|---|
    | `"pipe-network"` | a water network state satisfies continuity exactly ... |

This script gathers those tables, grouped by the field of the checker module that reads each
kind, between the markers `<!-- kinds:begin -->` and `<!-- kinds:end -->` of
docs/certificate-format.md. A new kind is a new page (or a row in a related page): run this
script (scripts/regen.py does), never edit the table by hand.

It also writes the table of docs/certificate-kinds.md (everything from the line `<!-- kinds -->`
on): each kind, its claim, and the Python examples that call one of its producers (the functions
of python/englib_cert whose code names the kind, see scripts/py_exports.py).

Rules checked: every kind that a checker module lists (or Check.lean reads itself, `BUILT_IN`)
has exactly one row, every row names such a kind, and a page is named after the first kind of its table.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs" / "certificate-format.md"
LIST = ROOT / "docs" / "certificate-kinds.md"
EXAMPLES = ROOT / "examples" / "python"
#: The kind that every language's example produces.
EVERY_LANGUAGE = "truss-equilibrium"
KINDS = ROOT / "docs" / "kinds"
CERT = ROOT / "Englib" / "Cert"
BEGIN, END = "<!-- kinds:begin -->", "<!-- kinds:end -->"
#: Kinds that Englib/Cert/Check.lean reads itself, with the checker module behind them.
BUILT_IN = {"truss-equilibrium": "Cert.Civil.Truss.Equilibrium",
            "requirements": "Cert.Practice.Requirements",
            "assurance-case": "Cert.Practice.AssuranceCase"}
ROW = re.compile(r'^\| `"([a-z0-9-]+)"` \| (.+) \|$')


def handlers() -> dict[str, str]:
    """Each kind a checker module lists, and the folder (group) of that module."""
    out = {k: m.split(".")[1] for k, m in BUILT_IN.items()}
    for f in sorted(CERT.rglob("*.lean")):
        for m in re.finditer(r'kind := "([a-z0-9-]+)"', f.read_text(encoding="utf-8")):
            rel = f.relative_to(CERT).parts
            out[m.group(1)] = rel[0] if len(rel) > 1 else ""
    return out


def group_names() -> dict[str, str]:
    groups = json.loads((ROOT / "docs" / "classification.json").read_text())["groups"]
    names = {g["folder"]: g["name"] for g in groups.values()}
    names.setdefault("Core", "Shared foundations")
    return names


def pages() -> tuple[dict[str, tuple[str, str, str]], list[str]]:
    """Each documented kind: (page file, page title, claim); and the problems found."""
    rows, problems = {}, []
    for p in sorted(KINDS.glob("*.md")):
        lines = p.read_text(encoding="utf-8").split("\n")
        if not lines[0].startswith("# "):
            problems.append(f"{p.name}: the first line is not its title (`# ...`)")
            continue
        title = lines[0][2:].strip()
        if lines[1:4] != ["", "| `kind` | Claim |", "|---|---|"]:
            problems.append(f"{p.name}: the title is not followed by the table "
                            "`| `kind` | Claim |`")
            continue
        mine = []
        for l in lines[4:]:
            m = ROW.match(l)
            if not m:
                break
            mine.append(m.group(1))
            if m.group(1) in rows:
                problems.append(f'"{m.group(1)}" is in both {rows[m.group(1)][0]} and {p.name}')
            rows[m.group(1)] = (p.name, title, m.group(2).strip())
        if not mine:
            problems.append(f"{p.name}: its table names no kind")
        elif p.stem != mine[0]:
            problems.append(f"{p.name}: the page of a kind is named after its first kind, "
                            f"{mine[0]}.md")
    return rows, problems


def render(rows: dict[str, tuple[str, str, str]], where: dict[str, str]) -> str:
    names = group_names()
    out = [BEGIN, "",
           f"The {len(rows)} kinds, by the field of the module that checks them. Each page gives "
           "the fields of the certificate, what the checker proves, and its error messages.", ""]
    by: dict[str, list[str]] = {}
    for k in rows:
        by.setdefault(where.get(k, ""), []).append(k)
    for g in sorted(by, key=lambda g: (g != "Core", names.get(g, g))):
        out += [f"### {names.get(g, g) or 'Other'}", "", "| `kind` | Claim | Page |",
                "|---|---|---|"]
        for k in sorted(by[g]):
            page, title, claim = rows[k]
            out.append(f'| `"{k}"` | {claim} | [{title}](kinds/{page}) |')
        out.append("")
    out += ["A certificate without `kind` is a `truss-equilibrium` one. Any other `kind` is "
            "rejected.", "", END]
    return "\n".join(out)


def examples() -> dict[str, list[str]]:
    """Each kind and the Python examples that call one of its producers."""
    sys.path.insert(0, str(ROOT / "scripts"))
    from py_exports import scan
    producers = scan()[1]
    texts = {p.name: p.read_text(encoding="utf-8") for p in sorted(EXAMPLES.glob("*.py"))}
    out = {}
    for k, fns in producers.items():
        pat = re.compile(r"\b(" + "|".join(map(re.escape, sorted(fns))) + r")\(")
        out[k] = [n for n, t in texts.items() if pat.search(t)]
    return out


def render_list(rows: dict[str, tuple[str, str, str]]) -> str:
    ex = examples()
    out = ["<!-- kinds -->", "", f"The {len(rows)} certificate kinds (generated by "
           "`scripts/kinds_index.py`):", "", "| `kind` | Claim | Example producer |", "|---|---|---|"]
    for k in sorted(rows):
        page, _, claim = rows[k]
        if k == EVERY_LANGUAGE:
            where = "all languages"
        elif ex.get(k):
            where = ", ".join(f"[`{n}`](../examples/python/{n})" for n in ex[k])
        else:
            where = "—"
        out.append(f"| [`{k}`](kinds/{page}) | {claim} | {where} |")
    out += ["", "Interface: write JSON (the [format](certificate-format.md); the JSON Schema of each "
            "kind is in [`schemas/`](../schemas/), named after it), run",
            "`scripts/englib-check [--json] FILE...`, read the exit status",
            "(`0` verified, `1` rejected, `2` error).", ""]
    return "\n".join(out)


def main() -> int:
    rows, problems = pages()
    where = handlers()
    for k in sorted(set(where) - set(rows)):
        problems.append(f'"{k}" has a checker but no page: add docs/kinds/{k}.md')
    for k in sorted(set(rows) - set(where)):
        problems.append(f'"{k}" ({rows[k][0]}) is not a kind of any checker module')
    text = PAGE.read_text(encoding="utf-8")
    if BEGIN not in text or END not in text:
        problems.append(f"{PAGE.name}: the markers {BEGIN} and {END} are missing")
    else:
        a, rest = text.split(BEGIN, 1)
        new = a + render(rows, where) + rest.split(END, 1)[1]
        if "--check" in sys.argv:
            if new != text:
                problems.append("docs/certificate-format.md is out of date: run "
                                "python3 scripts/kinds_index.py")
        else:
            PAGE.write_text(new, encoding="utf-8")
    old = LIST.read_text(encoding="utf-8")
    if "<!-- kinds -->" not in old:
        problems.append(f"{LIST.name}: the marker <!-- kinds --> is missing")
    else:
        new = old.split("<!-- kinds -->", 1)[0] + render_list(rows)
        if "--check" in sys.argv:
            if new != old:
                problems.append("docs/certificate-kinds.md is out of date: run "
                                "python3 scripts/kinds_index.py")
        else:
            LIST.write_text(new, encoding="utf-8")
    for p in problems:
        print("kinds_index:", p)
    if not problems:
        print(f"kinds_index: OK ({len(rows)} kinds in {len(list(KINDS.glob('*.md')))} pages)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())

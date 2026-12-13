#!/usr/bin/env python3
"""Generate the tables of modules in docs/fields/*.md from the modules' docstrings.

    python3 scripts/field_tables.py           # rewrite the tables
    python3 scripts/field_tables.py --check   # fail if one is out of date, or a rule is broken

A module that should appear in the table of its field says so in its module docstring, with a
`## Summary` section (just before `## Field`):

    ## Summary

    - Contents: robot arm with two links
    - Results: reach; lost directions

An item may go on over several lines, each indented by two spaces. An optional first item
`- Listed as:` replaces the module's name in the first column (for a row that covers several
modules, or adds a note). Modules without a summary (helpers) are not listed.

The page of a module is the page of its folder (`Englib/Control/...` → docs/fields/control.md).
Everything above the table of a page is kept; the table is rewritten, sorted by module. The
page of the checkers, docs/fields/checkers.md, lists every module of Englib/Cert with the kinds
it reads (from its `kinds` section), each linked to its page in docs/kinds/.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

from kinds_index import BUILT_IN

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "Englib"
FIELDS = ROOT / "docs" / "fields"
KINDS = ROOT / "docs" / "kinds"
#: Pages whose name is not the folder's name in lower case, words joined by hyphens.
PAGE_NAMES = {"OtherEngineering": "other"}
HEADER = "| Module | Contents | Key proved results |"
CHECKERS_HEADER = "| Module | Reads |"
CHECKERS_TAIL = ("`scripts/module_stats.py` counts the theorems and lines of Lean; CI audits the "
                 "axioms of every declaration (`scripts/CheckAxioms.lean`).")
ITEM = re.compile(r"^- (Listed as|Contents|Results): (.*)$")


def page_of(folder: str) -> str:
    return PAGE_NAMES.get(folder, re.sub(r"(?<!^)(?=[A-Z])", "-", folder).lower()) + ".md"


def docstring(path: Path) -> str:
    s = path.read_text(encoding="utf-8")
    i = s.find("/-!")
    return "" if i < 0 else s[i:s.find("\n-/", i)]


def summary(doc: str) -> tuple[dict[str, str], list[str]]:
    """The items of the `## Summary` section of a module docstring, and the problems found."""
    m = re.search(r"^## Summary\n\n(.*?)(?=^## |\Z)", doc, re.M | re.S)
    if not m:
        return {}, []
    items: dict[str, str] = {}
    problems, last = [], None
    for line in m.group(1).rstrip("\n").split("\n"):
        it = ITEM.match(line)
        if it:
            last = it.group(1)
            items[last] = it.group(2).strip()
        elif line.startswith("  ") and last:
            items[last] += " " + line.strip()
        elif line.strip():
            problems.append(f"unexpected line in ## Summary: {line[:60]!r}")
    for need in ("Contents", "Results"):
        if need not in items:
            problems.append(f"## Summary has no `- {need}:` item")
    return items, problems


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(LIB).with_suffix("").parts)


def field_rows() -> tuple[dict[str, list[tuple[str, str]]], list[str]]:
    """Each page's rows (module, row text), and the problems found."""
    pages: dict[str, list[tuple[str, str]]] = {}
    problems = []
    for f in sorted(LIB.rglob("*.lean")):
        rel = f.relative_to(LIB).parts
        if rel[0] == "Cert" or len(rel) < 2:
            continue
        items, bad = summary(docstring(f))
        name = module_name(f)
        problems += [f"{f.relative_to(ROOT)}: {b}" for b in bad]
        if not items or bad:
            continue
        cell = items.get("Listed as", f"`{name}`")
        row = f"| {cell} | {items['Contents']} | {items['Results']} |"
        pages.setdefault(page_of(rel[0]), []).append((name, row))
    return pages, problems


def kind_pages() -> dict[str, str]:
    """Each kind and the page that documents it (see scripts/kinds_index.py)."""
    out = {}
    for p in sorted(KINDS.glob("*.md")):
        for l in p.read_text(encoding="utf-8").split("\n")[4:]:
            m = re.match(r'^\| `"([a-z0-9-]+)"` \|', l)
            if not m:
                break
            out[m.group(1)] = p.name
    return out


def checker_rows() -> list[str]:
    where = kind_pages()
    rows = []
    for f in sorted((LIB / "Cert").rglob("*.lean")):
        kinds = re.findall(r'kind := "([a-z0-9-]+)"', f.read_text(encoding="utf-8"))
        kinds += [k for k, m in BUILT_IN.items() if m == module_name(f)]
        if kinds:
            reads = ", ".join(f'[`"{k}"`](../kinds/{where[k]})' if k in where else f'`"{k}"`'
                              for k in kinds)
        else:
            t = re.search(r"^# (.+)$", docstring(f), re.M)
            reads = t.group(1).strip() if t else "—"
        rows.append(f"| `{module_name(f)}` | {reads} |")
    return rows


def rewrite(page: Path, header: str, rows: list[str], tail: str | None) -> str:
    text = page.read_text(encoding="utf-8")
    k = text.find(header)
    if k < 0:
        raise ValueError(f"{page.name}: no table header {header!r}")
    cols = header.count("|") - 1
    out = text[:k] + "\n".join([header, "|" + "---|" * cols] + rows) + "\n"
    return out + (f"\n{tail}\n" if tail else "")


def main() -> int:
    pages, problems = field_rows()
    new: dict[Path, str] = {}
    for p in sorted(FIELDS.glob("*.md")):
        try:
            if p.name == "checkers.md":
                new[p] = rewrite(p, CHECKERS_HEADER if CHECKERS_HEADER in p.read_text()
                                 else HEADER, checker_rows(), CHECKERS_TAIL)
                new[p] = new[p].replace(HEADER + "\n|---|---|---|", CHECKERS_HEADER + "\n|---|---|")
            else:
                new[p] = rewrite(p, HEADER, [r for _, r in sorted(pages.pop(p.name, []))], None)
        except ValueError as e:
            problems.append(str(e))
    for name in sorted(pages):
        problems.append(f"no page docs/fields/{name} for {len(pages[name])} modules "
                        "(create it with a title and the table header)")
    for p, text in new.items():
        if "--check" in sys.argv:
            if p.read_text(encoding="utf-8") != text:
                problems.append(f"docs/fields/{p.name} is out of date: run "
                                "python3 scripts/field_tables.py")
        else:
            p.write_text(text, encoding="utf-8")
    for p in problems:
        print("field_tables:", p)
    if not problems:
        print(f"field_tables: OK ({len(new)} pages)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())

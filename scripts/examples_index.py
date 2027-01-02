#!/usr/bin/env python3
"""Write docs/examples-by-problem.md: every Python example, grouped by engineering topic.

    python3 scripts/examples_index.py            # rewrite the page
    python3 scripts/examples_index.py --check    # fail if the page is out of date, or an
                                                 # example has no topic

Each line is the question the example answers, taken from the first paragraph of its
docstring (up to the first "?"), or its "Question: ...?" line. Each example names its topic in
its own docstring ("Topic: Control"), one of TOPICS below, so adding an example edits no shared
list.
"""

from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples" / "python"
PAGE = ROOT / "docs" / "examples-by-problem.md"

TOPICS: list[str] = [
    "Start here",
    "Beams, columns, frames and trusses",
    "Foundations, soil and slopes",
    "Pipes, pumps, tanks and water",
    "Heating, buildings and comfort",
    "Steam, turbines and heat exchangers",
    "Machines and mechanical parts",
    "Vibration",
    "Electrical power and wiring",
    "Electronics",
    "Logic circuits",
    "Control",
    "Robots",
    "Cars",
    "Aircraft and satellites",
    "Ships",
    "Chemical and food processes",
    "Biotechnology and health",
    "Environment and waste",
    "Nuclear and radiation",
    "Reliability, risk and quality",
    "Surveying and drawings",
    "Materials, light and thin films",
    "Communications",
    "Money, projects and planning",
    "How wrong can a computer model be?",
    "Several fields at once",
]

TOPIC = re.compile(r"^Topic: (.+)$", re.M)
QUESTION = re.compile(r"^Question: ((?:.|\n    )+)$", re.M)


def docstring(name: str) -> str:
    """The module docstring of one example."""
    return ast.get_docstring(ast.parse((EXAMPLES / f"{name}.py").read_text())) or ""


def question(name: str) -> str:
    """The question of one example: its `Question:` line, or the start of its docstring up to
    the first "?"."""
    doc = docstring(name)
    m = QUESTION.search(doc)
    if m:
        return " ".join(m.group(1).split())
    first = " ".join(doc.split("\n\n")[0].split())
    if "?" not in first:
        sys.exit(f"examples_index: {name}.py does not start with a question; add a line "
                 "\"Question: ...?\" to its docstring")
    return first[: first.index("?") + 1]


def groups() -> list[tuple[str, list[str]]]:
    """Each topic, in the order of TOPICS, with its examples (by name). Exits when an example
    has no `Topic:` line or an unknown topic."""
    found: dict[str, list[str]] = {t: [] for t in TOPICS}
    problems = []
    for p in sorted(EXAMPLES.glob("*.py")):
        if p.name.startswith(("_", "make_")):
            continue
        m = TOPIC.search(docstring(p.stem))
        if m is None:
            problems.append(f"{p.name}: no \"Topic: ...\" line in its docstring")
        elif m.group(1) not in found:
            problems.append(f"{p.name}: unknown topic {m.group(1)!r} (one of TOPICS)")
        else:
            found[m.group(1)].append(p.stem)
    if problems:
        sys.exit("examples_index: " + "; ".join(problems))
    return [(t, found[t]) for t in TOPICS if found[t]]


def page() -> str:
    """The Markdown page."""
    out = ["# Examples by problem", "",
           "Each line is a question that one example answers. Each example has a case that is",
           "proved and a case that is refused, and says why. Run one with",
           "`python3 examples/python/<name>.py`; most take a few seconds. The data are invented",
           "but typical.", "",
           "Most examples write a certificate and check it. Those named `robust_…` check a",
           "formula for every input in a range; `root_…` check a solution of an equation;",
           "`trajectory_…` check a simulation over time. The [daily usage guide](daily-usage.md)",
           "shows how to do the same for your own calculations.", ""]
    out += ["Topics: " + " · ".join(
        f"[{t}](#{t.lower().replace(',', '').replace('?', '').replace(' ', '-')})"
        for t, _ in groups()), ""]
    for title, names in groups():
        out += [f"## {title}", ""]
        for n in names:
            out.append(f"- {question(n)} "
                       f"[`{n}.py`](../examples/python/{n}.py)")
        out.append("")
    return "\n".join(out)


def main() -> None:
    listed = [n for _, names in groups() for n in names]
    text = page()
    if "--check" in sys.argv:
        if not PAGE.exists() or PAGE.read_text() != text:
            sys.exit("examples_index: docs/examples-by-problem.md is out of date; "
                     "run python3 scripts/examples_index.py")
        print(f"examples_index: OK ({len(listed)} examples)")
    else:
        PAGE.write_text(text)
        print(f"examples_index: wrote {PAGE.relative_to(ROOT)} ({len(listed)} examples)")


if __name__ == "__main__":
    main()

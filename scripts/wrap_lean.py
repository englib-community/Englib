#!/usr/bin/env python3
"""Wrap Lean lines over 100 characters that `scripts/lightify.py` wrote.

    python3 scripts/wrap_lean.py FILE...

A definition is broken after `:=`, a list after a `,`, a binder list before a `(`, a conjunction
after `∧`, a message
with a string gap (`\\` at the end of a line). It prints the lines it could not wrap.
"""

from __future__ import annotations

import sys

LIMIT = 100


def wrap(line: str, in_string: bool = False) -> list[str] | None:
    """`line` as several lines of at most `LIMIT` characters, or `None`. A line that goes on
    a string (`in_string`: the line before ends with `\\`) is cut only at a space of the
    string, never in its text."""
    ind = len(line) - len(line.lstrip())
    if in_string:
        end = line.find('"') if '"' in line else len(line)
        depth, cut = 0, None
        for j, c in enumerate(line[:end]):
            depth += (c == "{") - (c == "}")
            if c == " " and depth == 0 and ind < j < LIMIT - 2:
                cut = j
        return None if cut is None else [line[:cut + 1] + "\\", " " * ind + line[cut + 1:]]
    if ' := ' in line and not line.rstrip().endswith(":= by"):
        a = line.index(" := ")
        head, tail = line[:a + 3], " " * (ind + 2) + line[a + 4:]
        if len(head) <= LIMIT and len(tail) <= LIMIT:
            return [head, tail]
    if 's!"' in line or line.lstrip().startswith(('throw "', '"')):
        q, depth, cut = line.index('"'), 0, None
        for j, c in enumerate(line):
            depth += (c == "{") - (c == "}")
            if c == " " and depth == 0 and q < j < LIMIT - 5:
                cut = j
        if cut is not None:
            return [line[:cut + 1] + "\\", " " * (ind + 2) + line[cut + 1:]]
    cuts = [j for j in range(ind + 8, LIMIT - 3) if line.startswith(" ∧ ", j)]
    if cuts:
        j = cuts[-1]
        return [line[:j + 2], " " * (ind + 2) + line[j + 3:]]
    cuts = [j for j in range(ind + 8, LIMIT - 1) if line.startswith(", ", j)]
    if cuts and "[" in line[:cuts[-1]]:
        j = cuts[-1]
        return [line[:j + 1], " " * (ind + 4) + line[j + 2:]]
    cuts = [j for j in range(ind + 8, LIMIT) if line.startswith(" (", j)]
    if cuts:
        j = cuts[-1]
        return [line[:j], " " * (ind + 4) + line[j + 1:]]
    return None


def main() -> int:
    bad = 0
    for f in sys.argv[1:]:
        lines = open(f, encoding="utf-8").read().split("\n")
        out = []
        for line in lines:
            todo = [line]
            while todo:
                x = todo.pop(0)
                if len(x) <= LIMIT:
                    out.append(x)
                    continue
                parts = wrap(x, bool(out) and out[-1].endswith("\\"))
                if parts is None:
                    print(f"{f}: not wrapped: {x[:80]}")
                    bad += 1
                    out.append(x)
                else:
                    todo = parts + todo
        if out != lines:
            open(f, "w", encoding="utf-8").write("\n".join(out))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

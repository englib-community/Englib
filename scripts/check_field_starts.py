#!/usr/bin/env python3
"""Runs the "Try it" example of every page of docs/fields/.

    python3 scripts/check_field_starts.py [--checker PATH]

Each page of a field may start with a section `## Try it` that holds Python blocks. A block
builds two certificates, `good` and `bad`, and ends with `results = check([good, bad])`. This
script runs each block with the Python package of the repository and the checker, and fails
unless the first certificate is accepted and the second is refused with a reason, so that the
first thing a newcomer copies from a page works.
"""
from __future__ import annotations

import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
SECTION = re.compile(r"^## Try it\n(.*?)(?=^\| Module \||\Z)", re.S | re.M)
BLOCK = re.compile(r"```python\n(.*?)```", re.S)


def main() -> int:
    """Runs each example; returns 1 if one fails."""
    args = sys.argv[1:]
    if "--checker" in args:
        os.environ["ENGLIB_CHECK"] = args[args.index("--checker") + 1]
    failed = 0
    count = 0
    for page in sorted((ROOT / "docs" / "fields").glob("*.md")):
        m = SECTION.search(page.read_text(encoding="utf-8"))
        if not m:
            continue
        for n, block in enumerate(BLOCK.findall(m.group(1)), 1):
            count += 1
            scope: dict = {}
            try:
                exec(compile(block, str(page), "exec"), scope)
                good, bad = scope["results"]
                problems = []
                if not good.ok:
                    problems.append(f"the first certificate is refused: {good.error}")
                if bad.ok or not bad.error:
                    problems.append("the second certificate is not refused with a reason")
                elif "with_validity" in block and "outside the range" not in bad.error:
                    problems.append(f"the second certificate is refused for another reason: "
                                    f"{bad.error}")
            except Exception as e:  # noqa: BLE001 (any error in an example is a failure)
                problems = [f"{type(e).__name__}: {e}"]
            if problems:
                failed += 1
                print(f"FAIL {page.name} block {n}: " + "; ".join(problems))
    print(f"{count} examples run, {failed} failed")
    return 1 if failed or count == 0 else 0


if __name__ == "__main__":
    sys.exit(main())

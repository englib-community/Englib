#!/usr/bin/env python3
"""Judges each solver result twice: with the usual grid study, and with Englib's checker.

The claim is the same for all: the number the program reports is within 1 % of the exact answer of
the equations as specified in README.md. Englib sees only the result file, the number and the
specification.

    python3 evaluate.py              # all results; about 2 minutes on 4 cores
    python3 evaluate.py right        # some of them
    python3 evaluate.py --write      # also write table.json and the table in README.md
"""

from __future__ import annotations

import json
import math
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import check, read_fraction, vtu_triangles  # noqa: E402
from englib_cert import tri_error_certificate, tri_goal  # noqa: E402
from englib_cert.tri import tri_boundary  # noqa: E402

CLAIM = F(1, 100)
#: The usual limits of a grid study: safety factor 1.25 (three grids), an index of 1 % at most, and
#: an observed order that is neither absent nor implausible for elements of order 2.
SAFETY, INDEX, ORDERS = 1.25, 0.01, (0.5, 2.5)


def grid_study(steps, values) -> tuple[bool, str]:
    """What an engineer does with three grids: observed order and grid convergence index."""
    coarse, middle, fine = values
    r = steps[1] / steps[2]
    change = (coarse - middle) / (middle - fine)
    if change <= 0:
        return False, "does not converge steadily"
    order = math.log(change) / math.log(r)
    index = SAFETY * abs(middle - fine) / (r ** order - 1) / abs(fine) if order > 0 else math.inf
    good = ORDERS[0] <= order <= ORDERS[1] and index <= INDEX
    return good, f"order {order:.2f}, index {index:.2%}"


def specified(path) -> dict:
    """A certificate for the problem as specified, from the field in the result file."""
    nodes, triangles, rise = vtu_triangles(path, "rise")
    heated = [all(6 <= nodes[n][0] <= 8 and 2 <= nodes[n][1] <= 4 for n in t) for t in triangles]
    cooled, insulated = [], []
    for k, i in tri_boundary(triangles):
        ends = (triangles[k][i], triangles[k][(i + 1) % 3])
        (cooled if all(nodes[n][0] == 0 for n in ends) else insulated).append((k, i))
    # the support is held at 0: a field that is not 0 there is not a solution, whatever it reports
    for n, (x, _) in enumerate(nodes):
        if x == 0:
            rise[n] = 0.0
    cert = tri_error_certificate(nodes=nodes, triangles=triangles, a=F(2, 5), f=0,
                                 f_cells=[5 if h else 0 for h in heated], U=rise, fixed=cooled,
                                 insulated=insulated)
    return tri_goal(cert, weight=[F(1, 4) if h else 0 for h in heated])


def judge(reported: float, lo: F, hi: F) -> tuple[str, str]:
    """The claim against the range proved for the exact answer."""
    r = F(str(reported))
    if max(abs(r - lo) / lo, abs(r - hi) / hi) <= CLAIM and lo > 0:
        return "proved right", "within 1 % for every value of the range"
    nearest = min(max(r, lo), hi)
    if abs(r - nearest) > CLAIM * nearest:
        return "proved wrong", f"at least {float(abs(r - nearest) / nearest):.1%} off"
    return "not decided", "the range is too wide"


def evaluate(name: str) -> dict:
    data = json.loads((HERE / "results" / "reported.json").read_text())[name]
    usual, why = grid_study(data["steps"], data["reported"])
    row = {"solver": name, "mistake": data["mistake"], "reported": data["reported"][-1],
           "usual": "accepted" if usual else "doubtful", "usualWhy": why}
    cert = specified(HERE / "results" / f"{name}.vtu")
    res = check([cert])[0]
    if not res.ok:
        return {**row, "englib": "not decided", "englibWhy": str(res.error)}
    lo, hi = (read_fraction(cert["goal"][k]) for k in ("lo", "hi"))
    verdict, why = judge(row["reported"], lo, hi)
    return {**row, "low": round(float(lo), 3), "high": round(float(hi), 3), "englib": verdict,
            "englibWhy": why}


def table(rows) -> str:
    lines = ["| Solver | Its mistake | Reported (K) | Grid study | Proved range (K) | Englib |",
             "|---|---|---|---|---|---|"]
    for r in rows:
        proved = f"{r['low']} to {r['high']}" if "low" in r else "none"
        lines.append(f"| {r['solver']} | {r['mistake'] or 'none'} | {r['reported']:.2f} | "
                     f"{r['usual']} ({r['usualWhy']}) | {proved} | "
                     f"**{r['englib']}** ({r['englibWhy']}) |")
    return "\n".join(lines)


def main() -> int:
    known = json.loads((HERE / "results" / "reported.json").read_text())
    names = [a for a in sys.argv[1:] if a != "--write"] or list(known)
    with ProcessPoolExecutor(min(len(names), os.cpu_count() or 1)) as ex:
        rows = list(ex.map(evaluate, names))
    print(table(rows))
    if "--write" in sys.argv:
        (HERE / "table.json").write_text(json.dumps(rows, indent=1) + "\n")
        page = HERE / "README.md"
        page.write_text(re.sub(r"(<!-- table -->\n).*?(<!-- /table -->)",
                               lambda m: m.group(1) + table(rows) + "\n" + m.group(2),
                               page.read_text(), flags=re.S))
    return 0


if __name__ == "__main__":
    sys.exit(main())

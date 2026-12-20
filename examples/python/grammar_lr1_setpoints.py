#!/usr/bin/env python3
"""Is a language of setpoint formulas unambiguous, though not LL(1)? The grammar is invented.

A controller reads setpoint formulas such as ``if level > 80 then flow := flow - 2 * step;
end_if``. Arithmetic is written with left-recursive productions (``sum → sum + term``), which
group ``a - b - c`` as ``(a - b) - c`` and give ``*`` precedence over ``-``: the usual way for
parser generators such as Yacc and Bison. Left recursion is never LL(1), and the ``cfg-ll1``
certificate is refused; the ``cfg-lr1`` certificate (an LALR(1) automaton with no conflict)
proves that every formula still has a single parse tree.

Written without the levels (``expr → expr op expr``), the grammar is ambiguous: its automaton
has conflicts, and the certificate is refused, naming them. A certificate with an item removed
from a state is refused too, naming the missing item.

Usage:
    python3 grammar_lr1_setpoints.py            # build, check, print a summary
    python3 grammar_lr1_setpoints.py --write    # also refresh examples/certificates/

Question: Does every setpoint formula have one reading, though the grammar is not LL(1)?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, cfg_ll1_certificate, cfg_lr1_certificate, check,
                         lark_grammar, ll1_conflicts, lr1_conflicts)

#: Formulas with levels: comparison, sum, product, factor (all left-recursive).
LEVELS = lark_grammar('''
program: stmt | program stmt
stmt: NAME ":=" expr ";" | "if" cond "then" program "end_if" ";"
cond: expr "<" expr | expr ">" expr | expr "=" expr
expr: expr "+" term | expr "-" term | term
term: term "*" factor | term "/" factor | factor
factor: NAME | NUMBER | "(" expr ")" | "-" factor
''')

#: The same formulas without levels: ``a - b * c`` has two readings.
FLAT = lark_grammar('''
program: stmt | program stmt
stmt: NAME ":=" expr ";" | "if" cond "then" program "end_if" ";"
cond: expr "<" expr | expr ">" expr | expr "=" expr
expr: expr "+" expr | expr "-" expr | expr "*" expr | expr "/" expr | NAME | NUMBER
    | "(" expr ")" | "-" expr
''')


def missing_item(c):
    """A tampered certificate: an item removed from the closure of the initial state."""
    bad = copy.deepcopy(c)
    items = bad["states"][0]["items"]
    for i, it in enumerate(items):
        if it["dot"] == 0 and it["production"] not in (0, 1):
            del items[i]
            break
    bad["name"] = "setpoint formulas (an item removed)"
    return bad


GOOD_LR1 = cfg_lr1_certificate(LEVELS, name="setpoint formulas")
GOOD = {"cfg_lr1_setpoint_formulas": GOOD_LR1}
BAD = {"cfg_ll1_setpoint_formulas": cfg_ll1_certificate(LEVELS, name="setpoint formulas"),
       "cfg_lr1_setpoint_formulas_flat": cfg_lr1_certificate(FLAT, strict=False,
                                                             name="setpoint formulas, flat"),
       "cfg_lr1_setpoint_formulas_item_removed": missing_item(GOOD_LR1)}


def main() -> int:
    print(f"with levels: {len(ll1_conflicts(LEVELS))} LL(1) conflicts, "
          f"{len(lr1_conflicts(LEVELS))} LALR(1) conflicts, {len(GOOD_LR1['states'])} states")
    print(f"flat: {len(lr1_conflicts(FLAT))} LALR(1) conflicts\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:56s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:150]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

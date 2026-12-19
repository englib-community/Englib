#!/usr/bin/env python3
"""Is the language of alarm rules unambiguous? All grammars are invented.

A controller reads alarm rules such as ``when level above 80 and pump off or valve open then
alarm``. Written the obvious way, the grammar lets ``and`` and ``or`` group either way, and the
rule above has two readings: ``(level above 80 and pump off) or valve open``, which sounds the
alarm whenever the valve is open, and ``level above 80 and (pump off or valve open)``, which
does not. A search finds that string with its two parse trees, and the ``cfg-ambiguous``
certificate proves the grammar ambiguous. The same grammar is refused as LL(1).

The fixed language allows only one of ``and`` and ``or`` at each level, with parentheses to
nest them, and is left-factored. Its ``cfg-ll1`` certificate (nullable symbols, FIRST, FOLLOW
and the LL(1) table) proves every rule has a single parse tree. The naive grammar claimed LL(1)
is refused, naming its conflicts, and a witness that gives one derivation twice is refused.

Usage:
    python3 grammar_alarm_rules.py            # build, check, print a summary
    python3 grammar_alarm_rules.py --write    # also refresh examples/certificates/

Question: Can a rule written for a controller be read two ways?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, cfg_ambiguous_certificate, cfg_ll1_certificate, check,
                         find_ambiguity, lark_grammar, ll1_conflicts)

#: The obvious grammar (Lark notation): ``and`` and ``or`` group either way.
NAIVE = lark_grammar('''
rule: "when" cond "then" action
cond: cond "and" cond | cond "or" cond | "(" cond ")" | test
test: SENSOR "above" NUMBER | SENSOR "below" NUMBER | DEVICE "on" | DEVICE "off" | VALVE "open"
action: "alarm" | "stop" DEVICE
''')

#: The fixed grammar: one of ``and``/``or`` per level, parentheses to nest; left-factored.
FIXED = lark_grammar('''
rule: "when" cond "then" action
cond: unit more
more: ("and" unit)+ | ("or" unit)+ |
unit: "(" cond ")" | test
test: SENSOR level | DEVICE state | VALVE "open"
level: "above" NUMBER | "below" NUMBER
state: "on" | "off"
action: "alarm" | "stop" DEVICE
''')


def naive_ambiguous():
    """The search finds a rule with two parse trees."""
    rule = ['"when"', "SENSOR", '"above"', "NUMBER", '"and"', "DEVICE", '"off"', '"or"',
            "VALVE", '"open"', '"then"', '"alarm"']
    found = find_ambiguity(NAIVE, strings=[rule], tries=0)
    assert found is not None
    tokens, d1, d2, _ = found
    return cfg_ambiguous_certificate(NAIVE, tokens, [d1, d2], name="alarm rules, naive")


def same_twice(c):
    """A false witness: one derivation given twice."""
    bad = copy.deepcopy(c)
    bad["derivations"] = [bad["derivations"][0], bad["derivations"][0]]
    bad["name"] = "alarm rules, naive (the same derivation twice)"
    return bad


AMBIGUOUS = naive_ambiguous()
GOOD = {"cfg_ambiguous_alarm_rules": AMBIGUOUS,
        "cfg_ll1_alarm_rules_fixed": cfg_ll1_certificate(FIXED, name="alarm rules, fixed")}
BAD = {"cfg_ll1_alarm_rules_naive": cfg_ll1_certificate(NAIVE, name="alarm rules, naive"),
       "cfg_ambiguous_alarm_rules_same_twice": same_twice(AMBIGUOUS)}


def main() -> int:
    words = " ".join(t.strip('"') for t in AMBIGUOUS["string"])
    print(f"naive grammar: {len(ll1_conflicts(NAIVE))} LL(1) conflicts; two parse trees for")
    print(f"  {words}")
    print(f"fixed grammar: {len(ll1_conflicts(FIXED))} LL(1) conflicts\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:46s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:150]}")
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

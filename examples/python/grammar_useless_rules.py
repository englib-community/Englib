#!/usr/bin/env python3
"""Does every rule of a configuration language serve? All grammars are invented.

A machine reads its settings from a file such as ``[spindle] speed = 800 rpm to 1200 rpm``.
After a few edits the grammar has two rules that no file can use: ``legacy``, the old form
``name: value``, which no rule refers to any more, and ``unit``, which only ever refers to
itself (``unit per unit``) and so derives no text at all. The production ``value: NUMBER unit``
that uses it is dead too. Such rules hide mistakes: a setting the authors believe is accepted
never is.

The ``cfg-useful`` certificate gives, for each nonterminal, a production that derives text from
it (in an order where each uses only nonterminals shown before) and one that reaches it from
the start. The checker proves that every production is then used in some file. The edited
grammar is refused, naming the rules that derive nothing and those that cannot be reached; the
cleaned grammar is proved.

Usage:
    python3 grammar_useless_rules.py            # build, check, print a summary
    python3 grammar_useless_rules.py --write    # also refresh examples/certificates/

Question: Does every rule of a grammar take part in some text of the language?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, cfg_useful_certificate, check, lark_grammar,
                         useless_symbols)

#: The grammar after a few edits (Lark notation).
EDITED = lark_grammar('''
config: section+
section: "[" NAME "]" setting*
setting: NAME "=" value | NAME "=" value "to" value
value: NUMBER | NUMBER unit | NUMBER UNIT | STRING | list
list: "[" value ("," value)* "]"
legacy: NAME ":" value
unit: unit "per" unit
''')

#: The cleaned grammar: the old form and the self-referring unit rule removed.
CLEANED = lark_grammar('''
config: section+
section: "[" NAME "]" setting*
setting: NAME "=" value | NAME "=" value "to" value
value: NUMBER | NUMBER UNIT | STRING | list
list: "[" value ("," value)* "]"
''')

GOOD = {"cfg_useful_config": cfg_useful_certificate(CLEANED, name="machine settings, cleaned")}
BAD = {"cfg_useful_config_edited": cfg_useful_certificate(EDITED, strict=False,
                                                          name="machine settings, edited")}


def main() -> int:
    dead, unreached = useless_symbols(EDITED)
    print(f"edited grammar: derive no text {dead}; unreachable {unreached}")
    try:
        cfg_useful_certificate(EDITED)
    except ValueError as e:
        print(f"producer: {e}\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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

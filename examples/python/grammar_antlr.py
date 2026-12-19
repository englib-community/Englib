#!/usr/bin/env python3
"""Three grammars from the ANTLR grammars repository: one LL(1), two ambiguous.

The ANTLR 4 grammars repository (github.com/antlr/grammars-v4, commit 7f7aa9e10e45) holds grammars
for many languages. Their parser rules are read here as plain context-free grammars over
tokens (``antlr_grammar``; lexer rules are left out):

* ``lambda.g4``, the lambda calculus: LL(1). The ``cfg-ll1`` certificate proves that every
  term has a single parse tree.
* ``sexpression.g4``, S-expressions: ``( a . b )`` is both a list of three items (``.`` is
  also an atom) and a dotted pair. The ``cfg-ambiguous`` certificate gives a string with two
  parse trees.
* ``arithmetic.g4``, equations: ``expression`` is ambiguous as a plain grammar
  (``a * b - c = 1``). ANTLR reads it one way, by the order of the alternatives; the grammar alone
  does not decide.

The invalid certificates claim the S-expression grammar is LL(1) (refused, with the
conflicting productions) and give one derivation of the arithmetic witness twice.

Usage:
    python3 grammar_antlr.py            # build, check, print a summary
    python3 grammar_antlr.py --write    # also refresh examples/certificates/

The grammars keep their licences, reproduced below.

lambda.g4 and arithmetic.g4:

BSD License

Copyright (c) 2013, Tom Everett
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:

1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in the
   documentation and/or other materials provided with the distribution.
3. Neither the name of Tom Everett nor the names of its contributors
   may be used to endorse or promote products derived from this software
   without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

sexpression.g4:

The MIT License

Copyright (c) 2008 Robert Stehwien

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.

Question: Can a grammar of a programming language read one text two ways?
Topic: Several fields at once
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, antlr_grammar, cfg_ambiguous_certificate,
                         cfg_ll1_certificate, check, find_ambiguity, ll1_conflicts)

#: Where the grammars come from (their licences are above).
SOURCE = "antlr/grammars-v4 at 7f7aa9e10e45"

#: Parser rules of lambda.g4 (BSD licence, Copyright (c) 2013, Tom Everett).
LAMBDA = antlr_grammar(r"""
file_
    : expression EOF
    ;
expression
    : VARIABLE
    | function_
    | application
    ;
function_
    : 'λ' VARIABLE '.' scope
    ;
application
    : '(' expression expression ')'
    ;
scope
    : expression
    ;
""")

#: Parser rules of arithmetic.g4 (BSD licence, Copyright (c) 2013, Tom Everett).
ARITHMETIC = antlr_grammar(r"""
file_
    : equation* EOF
    ;
equation
    : expression relop expression
    ;
expression
    : expression POW expression
    | expression (TIMES | DIV) expression
    | expression (PLUS | MINUS) expression
    | LPAREN expression RPAREN
    | (PLUS | MINUS)* atom
    ;
atom
    : scientific
    | variable
    ;
scientific
    : SCIENTIFIC_NUMBER
    ;
variable
    : VARIABLE
    ;
relop
    : EQ
    | GT
    | LT
    ;
""")

#: Parser rules of sexpression.g4 (MIT licence, Copyright (c) 2008 Robert Stehwien).
SEXPRESSION = antlr_grammar(r"""
sexpr
    : item* EOF
    ;
item
    : atom
    | list_
    | LPAREN item DOT item RPAREN
    ;
list_
    : LPAREN item* RPAREN
    ;
atom
    : STRING
    | SYMBOL
    | NUMBER
    | DOT
    ;
""")


def witness(g, symbols, name, strings=()):
    """A string with two parse trees, as a certificate."""
    found = find_ambiguity(g, strings=strings, symbols=symbols, tries=100)
    assert found is not None
    tokens, d1, d2, _ = found
    return cfg_ambiguous_certificate(g, tokens, [d1, d2], name=name)


SEXPR = witness(SEXPRESSION, ["item"], f"sexpression.g4 ({SOURCE}, MIT licence)",
                strings=[["LPAREN", "SYMBOL", "DOT", "SYMBOL", "RPAREN"]])
ARITH = witness(ARITHMETIC, ["expression"], f"arithmetic.g4 ({SOURCE}, BSD licence)",
                strings=[["VARIABLE", "TIMES", "VARIABLE", "MINUS", "VARIABLE", "EQ",
                          "SCIENTIFIC_NUMBER"]])


def same_twice(c):
    """A false witness: one derivation given twice."""
    bad = copy.deepcopy(c)
    bad["derivations"] = [bad["derivations"][0], bad["derivations"][0]]
    return bad


GOOD = {"cfg_ll1_antlr_lambda":
        cfg_ll1_certificate(LAMBDA, name=f"lambda.g4 ({SOURCE}, BSD licence)"),
        "cfg_ambiguous_antlr_sexpression": SEXPR,
        "cfg_ambiguous_antlr_arithmetic": ARITH}
BAD = {"cfg_ll1_antlr_sexpression":
       cfg_ll1_certificate(SEXPRESSION, name=f"sexpression.g4 ({SOURCE}, MIT licence)"),
       "cfg_ambiguous_antlr_arithmetic_same_twice": same_twice(ARITH)}


def main() -> int:
    for name, g in (("lambda", LAMBDA), ("sexpression", SEXPRESSION),
                    ("arithmetic", ARITHMETIC)):
        print(f"{name:12s} {len(g['productions']):3d} productions, "
              f"{len(ll1_conflicts(g))} LL(1) conflicts")
    for c in (SEXPR, ARITH):
        print(f"two parse trees: {' '.join(c['string'])}")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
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

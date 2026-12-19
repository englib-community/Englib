# Context-free grammar: LL(1), hence unambiguous

| `kind` | Claim |
|---|---|
| `"cfg-ll1"` | a context-free grammar over tokens is LL(1), so every string has at most one parse tree |

A grammar gives its `terminals` (tokens), `nonterminals`, `start` symbol and `productions`
(`lhs` and `rhs`, numbered from 0; an empty `rhs` is an empty production). The certificate gives
the `nullable` nonterminals, `first` and `follow` of each nonterminal (`end: true` when the end
of the input follows it), and the LL(1) `table`: for a nonterminal and a lookahead (a `token`,
or `end: true`), the production to expand.

The checker does not compute the sets: it checks that they are closed (each production adds
nothing new to them), which makes them contain the true sets, and that every lookahead a
production predicts leads back to that production in the table. Two productions of one
nonterminal can therefore not share a lookahead. The work is linear in the size of the grammar
times the number of tokens, with no loop over pairs of productions.

Proved (`Englib.Grammar.LL1.unambiguous`): two leftmost derivations of the same string from the
start symbol are equal, so the grammar is unambiguous. When the check fails, the message names
the set that is not closed, or the lookahead that two productions share.

What it does not say:

* The grammar is over tokens: how characters become tokens (the lexer, whether keywords are
  reserved, the longest match) is not checked.
* Precedence and associativity declarations of a parser generator are outside the grammar.
* A grammar that is not LL(1) may still be unambiguous; ambiguity is undecidable in general.
* Whether the grammar describes the language intended is a question of review.

The Python producer `cfg_ll1_certificate` computes the sets; `lark_grammar` reads the EBNF of
Lark grammar files; `ll1_conflicts` and `useless_symbols` report problems before any certificate.

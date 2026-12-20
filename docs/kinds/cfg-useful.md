# Context-free grammar: every production is useful

| `kind` | Claim |
|---|---|
| `"cfg-useful"` | every production of a context-free grammar is used in some derivation of a string of tokens from the start symbol |

A rule that no text can use hides a mistake: a form the authors believe is accepted never is.
A nonterminal is useless when it derives no string of tokens (it only ever refers to itself,
for instance) or when no derivation from the start symbol reaches it (a rule left behind by an
edit). A production is useless when it uses a useless nonterminal.

The certificate gives the grammar (as for [`cfg-ll1`](cfg-ll1.md)) and two lists:

- `productive`: for each nonterminal, a `production` of it and a `rank`, where every
  nonterminal in the right side of that production has a lower rank. So each nonterminal
  derives a string of tokens, by induction on the rank.
- `reachable`: for each nonterminal other than the start, a `production` in whose right side it
  appears and a depth (in the field `rank`), where the left side of that production has a lower
  depth, the start having depth 0 whatever it is given. So each nonterminal is reachable from
  the start.

The checker does not search: it checks each entry once, in time linear in the size of the
grammar.

Proved (`Englib.Grammar.Useful.all_useful`, `Englib.Cert.VerifiedCfgUseful.useful`): **every
production is used in some leftmost derivation of a string of tokens from the start symbol**.
So no production can be removed without changing the language. When the check fails, the
message names the nonterminals not shown to derive a string of tokens and those not shown
reachable.

What it does not say:

* The grammar is over tokens: tokens that no production uses are not reported, and how
  characters become tokens (the lexer) is not checked.
* That the grammar describes the language intended (a question of review), or that it is
  unambiguous ([`cfg-ll1`](cfg-ll1.md), [`cfg-ambiguous`](cfg-ambiguous.md)).

The Python producer `cfg_useful_certificate` finds the productions, ranks and depths in linear
time; with `strict=True` (the default) it raises an error naming the useless nonterminals
instead. `useless_symbols` lists them without a certificate. Example:
`examples/python/grammar_useless_rules.py`.

Schema: [`schemas/cfg-useful.schema.json`](../../schemas/cfg-useful.schema.json);
authoritative definitions: `Englib/Core/Grammar/Defs.lean`, `Englib/Core/Grammar.lean`,
`Englib/Cert/Core/Grammar.lean`.

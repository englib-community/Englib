# Context-free grammar: LR(1), hence unambiguous

| `kind` | Claim |
|---|---|
| `"cfg-lr1"` | a context-free grammar over tokens has an LR(1) automaton without conflicts, so every string has at most one parse tree |

The grammar is given as for `cfg-ll1`. The certificate gives the `nullable` nonterminals,
`first` of each nonterminal, and the `states` of the automaton, state 0 being the initial state.
Each state lists its `items` (a `production`, the `dot`: how many symbols of its right side come
before it, and its `lookaheads`, with `end: true` for the end of the input) and its `goto`
transitions (a `symbol` and the `state` reached).

The checker builds the parsing table from the items: shift on a token after the dot, reduce on
the lookaheads of an item whose dot is at the end, accept at the end of the input in the state
reached from state 0 by the start symbol. Two different actions for one state and lookahead are
a conflict, and the certificate is refused, naming them. It then checks that the sets are closed
under the productions, that state 0 holds every production of the start symbol with the end as
lookahead, and that every item has its closure in its state and its successor in the state its
symbol leads to. The states may hold more than the true items: canonical LR(1) and LALR(1)
automata (as Yacc and Bison build) both pass when they have no conflict. Items with one
production and dot are checked together, so the work is about linear in the number of items:
an automaton of 217 states with 318,000 items (88 tokens) checks in under 1 s and 85 MB.

Proved (`Englib.Grammar.LR1.unambiguous`): each leftmost derivation of a string gives a run of
the shift-reduce parser of the automaton that accepts the string with that derivation, and the
parser is deterministic; so two leftmost derivations of the same string from the start symbol
are equal, and the grammar is unambiguous.

What it does not say:

* The grammar is over tokens: how characters become tokens (the lexer, whether keywords are
  reserved, the longest match) is not checked.
* Precedence and associativity declarations of a parser generator are outside the grammar: a
  grammar that relies on them to settle conflicts fails the check.
* A grammar that is not LR(1) may still be unambiguous; ambiguity is undecidable in general.
* Whether the grammar describes the language intended is a question of review.

The Python producer `cfg_lr1_certificate` builds the LALR(1) automaton, or the canonical LR(1)
one when LALR(1) has conflicts; `lr1_conflicts` lists the conflicts before any certificate.

# Context-free grammar: ambiguous

| `kind` | Claim |
|---|---|
| `"cfg-ambiguous"` | a string of tokens has two parse trees in a context-free grammar |

The certificate gives the grammar (as for `cfg-ll1`), a `string` of tokens and two
`derivations`: each the list of production numbers of a leftmost derivation from the start
symbol, in order (the preorder of a parse tree). The checker replays both, checks that each
derives exactly the string, and that they differ.

Proved (`Englib.Cert.VerifiedCfgAmbiguous.ambiguous`): the grammar is ambiguous.

What it does not say:

* A parser may still read the string one way, by rules outside the grammar (precedence, the
  order of alternatives, a longest match). The certificate shows where the grammar alone does
  not decide.
* That the two readings mean different things.

The Python producer `find_ambiguity` searches random strings derived from chosen nonterminals,
shortest first, and counts parse trees with a chart; finding none proves nothing.

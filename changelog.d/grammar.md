- Context-free grammars (`Englib.Core.Grammar`): leftmost derivations, ambiguity, and a proof
  that a grammar with a checked LL(1) certificate is unambiguous. Kinds `cfg-ll1` (nullable
  symbols, FIRST, FOLLOW and the table, checked by closure in linear time; a refusal names the
  conflicting productions) and `cfg-ambiguous` (a string with two leftmost derivations). The
  Python module `grammar` reads Lark and ANTLR 4 grammars, lists LL(1) conflicts and useless
  symbols, and searches for ambiguities. Examples: alarm rules, and three grammars from the
  ANTLR grammars repository.

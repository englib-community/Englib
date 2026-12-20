- New kind `cfg-useful`: every production of a context-free grammar is used in some derivation
  of a string of tokens from the start symbol (no useless or unreachable rule). For each
  nonterminal the certificate gives a production that derives tokens (with ranks) and one that
  reaches it from the start (with depths), checked in linear time. Theorem
  `Englib.Grammar.Useful.all_useful`. Python producer `cfg_useful_certificate`; example
  `grammar_useless_rules.py`.

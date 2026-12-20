- New kind `cfg-lr1`: an LR(1) automaton without conflicts (canonical LR(1) or LALR(1), as
  Yacc and Bison build) proves a context-free grammar unambiguous, including the left-recursive
  grammars that `cfg-ll1` refuses (`Englib.Grammar.LR1.unambiguous`, proved by following the
  shift-reduce parser). The checker builds the parsing table and names the conflicts. Python:
  `cfg_lr1_certificate`, `lr1_automaton`, `lr1_conflicts`; example `grammar_lr1_setpoints.py`.

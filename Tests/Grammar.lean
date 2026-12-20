/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: context-free grammars (leftmost derivations, LL(1) certificates)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib.Grammar

namespace Englib.Tests.Grammar

/-- `E → num R`, `R → + E | ε` (tokens `num` = 0, `+` = 1; `E` = 0, `R` = 1). -/
def sumG : Cfg := ⟨2, 2, #[(0, [.t 0, .n 1]), (1, [.t 1, .n 0]), (1, [])]⟩

/-- Its sets and table. -/
def sumC : LL1 where
  null A := A == 1
  first A b := (A == 0 && b == 0) || (A == 1 && b == 1)
  follow _ la := la == none
  table A la := match A, la with
    | 0, some 0 => some 0
    | 1, some 1 => some 1
    | 1, none => some 2
    | _, _ => none

#guard sumC.check sumG 0
-- Without the empty lookahead for `R`, a predicted production is missing from the table.
#guard !({ sumC with table := fun A la => if A == 1 && la == none then none else sumC.table A la }
  : LL1).check sumG 0
-- FOLLOW(E) without the end of the input is not closed.
#guard !({ sumC with follow := fun _ _ => false } : LL1).check sumG 0
-- `num + num`: derivation 0 1 0 2.
#guard derive sumG [.n 0] [0, 2, 1] == none
#guard derive sumG [.n 0] [0, 1, 0, 2] == some [0, 1, 0]

/-- `E → E + E | num`: ambiguous. -/
def ambG : Cfg := ⟨2, 1, #[(0, [.n 0, .t 1, .n 0]), (0, [.t 0])]⟩

#guard derive ambG [.n 0] [0, 1, 0, 1, 1] == some [0, 1, 0, 1, 0]
#guard derive ambG [.n 0] [0, 0, 1, 1, 1] == some [0, 1, 0, 1, 0]

/-- Usefulness of `sumG`: `R` derives tokens by `R → ε` (rank 0), `E` by `E → num R` (rank 1);
`R` is reached by `E → num R`. -/
def sumU : Useful where
  prodOf A := if A == 0 then 0 else 2
  rank A := if A == 0 then 1 else 0
  parent _ := 0
  depth A := A

#guard sumU.check sumG 0
-- equal ranks do not show that `E` derives tokens
#guard !({ sumU with rank := fun _ => 0 } : Useful).check sumG 0
-- a nonterminal `X → num` that nothing refers to is unreachable
#guard !sumU.check ⟨2, 3, sumG.prods.push (2, [.t 0])⟩ 0
-- `X → X` derives nothing
#guard !({ sumU with prodOf := fun A => if A == 0 then 0 else if A == 1 then 2 else 3 }
  : Useful).check ⟨2, 3, (sumG.prods.set! 1 (1, [.t 1, .n 0, .n 2])).push (2, [.n 2])⟩ 0

end Englib.Tests.Grammar

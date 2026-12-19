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

end Englib.Tests.Grammar

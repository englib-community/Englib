/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Risk of an accident with several causes: definitions

The definitions of `Englib.Practice.Risk` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib

namespace Risk

section Field

variable {n : Nat}

/-- Chance of the combination `w` (true: the part fails), for failure chances `p`.
Over `Rat`, the model's `chance` (`chanceQ_eq`). -/
def chanceQ (p : Fin n → Rat) (w : Fin n → Bool) : Rat :=
  (List.ofFn fun i => if w i then p i else 1 - p i).prod

end Field

variable {n : Nat}

end Risk

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Systems of equations: one true solution in a box (Krawczyk test): definitions

The definitions of `Englib.Core.Equations.Krawczyk` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Krawczyk

/-- The largest of `n` numbers, and 0. -/
def maxOf (n : Nat) (r : Fin n → Rat) : Rat := (List.finRange n).foldr (fun i a => max (r i) a) 0

namespace System

variable {sys}

end System

end Krawczyk

end Englib

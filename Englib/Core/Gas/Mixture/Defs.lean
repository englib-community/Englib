/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Gas.Nasa.Defs

/-!
# Ideal gas mixtures: heat and entropy changes: definitions

The definitions of `Englib.Core.Gas.Mixture` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Gas

namespace Species

variable (g : Species)

/-- `T` lies in one of the gas's temperature ranges. -/
def Covers (T : Rat) : Prop := (g.piece T).isSome

instance (T : Rat) : Decidable (g.Covers T) := by unfold Covers; infer_instance

end Species

end Gas

end Englib


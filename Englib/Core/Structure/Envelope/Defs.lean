/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Envelopes of load combinations: definitions

The definitions of `Englib.Core.Structure.Envelope` that the checker runs (see there for what they
mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Envelope

variable {n : Nat}

/-- Worst (largest) result over all combinations, `∑ max (loᵢ aᵢ) (hiᵢ aᵢ)`: the model's `worst`
over `Rat` (`worstQ_eq`); written by hand. -/
def worstQ (lo hi a : Fin n → Rat) : Rat :=
  (List.ofFn fun i => max (lo i * a i) (hi i * a i)).sum

/-- Best (smallest) result over all combinations, `∑ min (loᵢ aᵢ) (hiᵢ aᵢ)`: the model's `best`
over `Rat` (`bestQ_eq`); written by hand. -/
def bestQ (lo hi a : Fin n → Rat) : Rat :=
  (List.ofFn fun i => min (lo i * a i) (hi i * a i)).sum

end Envelope

end Englib

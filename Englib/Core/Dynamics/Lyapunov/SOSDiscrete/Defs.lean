/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.SOS.Defs

/-!
# Polynomial Lyapunov functions in discrete time: definitions

The definitions of `Englib.Core.Dynamics.Lyapunov.SOSDiscrete` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace MvPoly

/-- The map `f` as a family of polynomials indexed by `Nat` (the zero polynomial beyond `n`). -/
def fext {n : Nat} (f : Fin n → MvPoly) (i : Nat) : MvPoly := if h : i < n then f ⟨i, h⟩ else []

end MvPoly

open MvPoly

namespace DTSOSCert

variable {n m₁ m₂ m₃ : Nat}

end DTSOSCert

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Multi.Defs

/-!
# Polynomial Lyapunov functions by sums of squares: definitions

The definitions of `Englib.Core.Dynamics.Lyapunov.SOS` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace MvPoly

/-- The exponents of `xᵢ^k`. -/
def unitExp (i k : Nat) : List Nat := List.replicate i 0 ++ [k]

/-- `|x|² = x₀² + ⋯ + x_{n−1}²`. -/
def sqNorm (n : Nat) : MvPoly := (List.finRange n).map fun i => (1, unitExp i.val 2)

/-- The Lie derivative `∇V · f = Σᵢ (∂V/∂xᵢ) fᵢ`. -/
def lie {n : Nat} (V : MvPoly) (f : Fin n → MvPoly) : MvPoly :=
  (List.finRange n).flatMap fun i => mul (pd i.val V) (f i)

end MvPoly

open MvPoly

namespace SOSLyapunovCert

variable {n m₁ m₂ : Nat}

end SOSLyapunovCert

namespace SOSRegionCert

variable {n m₁ m₂ m₃ : Nat}

end SOSRegionCert

end Englib

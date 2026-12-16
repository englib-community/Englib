/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Log.Defs
public import Englib.Core.Water.Balance.Defs

/-!
# Entropy of water and steam, and the second law for turbines: definitions

The definitions of `Englib.Core.Water.Entropy` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace IF97

/-- Region 1, Table 3: `s = R (τ γ_τ - γ)`, as `Σ c (7.1 - π) ^ I` with
`c = R n (τ - 1.222) ^ (J - 1) (τ J - (τ - 1.222))`. -/
def coeffsS1 (T : Rat) : List (Rat × Nat) :=
  region1.map fun t =>
    (gasConstant * t.n * (1386 / T - 1222 / 1000) ^ (t.J - 1) *
      (1386 / T * t.J - (1386 / T - 1222 / 1000)), t.I.toNat)

/-- Region 2, Table 12 without the term `- R log π`: the ideal-gas part gives the constant
`R Σ n° τ ^ J° (J° - 1)`, the residual part `Σ c π ^ I` with `c = R n (τ - 0.5) ^ (J - 1) (τ J -
(τ - 0.5))`. -/
def coeffsS2 (T : Rat) : List (Rat × Nat) :=
  (gasConstant * (region2Ideal.map fun t => t.n * (540 / T) ^ t.J * (t.J - 1)).sum, 0) ::
    region2.map fun t =>
      (gasConstant * t.n * (540 / T - 1 / 2) ^ (t.J - 1) *
        (540 / T * t.J - (540 / T - 1 / 2)), t.I.toNat)

/-- Entropy of liquid water at a rational point: exact. -/
def rawEntropy1 (p T : Rat) : Rat := polyEvalQ (coeffsS1 T) (71 / 10 - p / (1653 / 100))

namespace Wet

end Wet

end IF97

namespace SteamBalance

open IF97

end SteamBalance

end Englib

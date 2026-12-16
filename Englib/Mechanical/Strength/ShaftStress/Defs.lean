/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Stresses in a round shaft: the test over the rationals

The test of `Englib.Mechanical.Strength.ShaftStress` computed without Mathlib, for the checker,
with the lower bound of `π` it uses. `ShaftStress.checkQ_iff` (in the model) proves that it is
the model's `Check`.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace ShaftStress

/-- The numerator of the largest normal stress: `4 |N| (d² + dᵢ²) + 32 |M| d`; the stress is
this over `π (d⁴ − dᵢ⁴)`. -/
def normalNumQ (d di N M : Rat) : Rat := 4 * N.abs * (d ^ 2 + di ^ 2) + 32 * M.abs * d

/-- The numerator of the largest shear stress: `16 |T| d`; the stress is this over
`π (d⁴ − dᵢ⁴)`. -/
def shearNumQ (d T : Rat) : Rat := 16 * T.abs * d

/-- **The test**: `0 ≤ dᵢ < d`, `0 < πₗ`, `0 ≤ σₐ`, and
`(4 |N| (d² + dᵢ²) + 32 |M| d)² + 3 (16 |T| d)² ≤ πₗ² (d⁴ − dᵢ⁴)² σₐ²`. -/
def CheckQ (piLo allowed d di N M T : Rat) : Prop :=
  0 ≤ di ∧ di < d ∧ 0 < piLo ∧ 0 ≤ allowed ∧
    normalNumQ d di N M ^ 2 + 3 * shearNumQ d T ^ 2 ≤
      piLo ^ 2 * (d ^ 4 - di ^ 4) ^ 2 * allowed ^ 2

instance (piLo allowed d di N M T : Rat) : Decidable (CheckQ piLo allowed d di N M T) := by
  unfold CheckQ; infer_instance

/-- The lower bound of `π` used by the checker: `3.141592 < π` (`Real.pi_gt_d6`). -/
def piLo : Rat := 3141592 / 1000000

end ShaftStress

end Englib

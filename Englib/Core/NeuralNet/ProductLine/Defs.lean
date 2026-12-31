/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Planes below a product: definitions

The definitions of `Englib.Core.NeuralNet.ProductLine` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace ProductLine

/-- The greatest `k` with `d x + e y + k ≤ A x y` for every `x` of `[l, u]` and `y` of `[m, v]`: the
difference is linear in each variable, so it is least at a corner. -/
def mulConst (A d e l u m v : Rat) : Rat :=
  min (min (A * l * m - d * l - e * m) (A * l * v - d * l - e * v))
    (min (A * u * m - d * u - e * m) (A * u * v - d * u - e * v))

/-- The greatest `k` with `d x + k ≤ A x²` for every `x` of `[l, u]`: at an end, or for `A > 0`
where the derivative is 0, if that is inside. -/
def squareConst (A d l u : Rat) : Rat :=
  if 0 < A ∧ 2 * A * l < d ∧ d < 2 * A * u then -(d * d) / (4 * A)
  else min (A * l * l - d * l) (A * u * u - d * u)

/-- The middle of `[l, u]`. The slopes used when none is given for a product, `A` times the middles
of the intervals of the two factors, are those of the plane half way between the two planes of
McCormick, on the side of either sign of `A`. For a square, twice the middle: the tangent there or
the chord. -/
def middle (l u : Rat) : Rat := (l + u) / 2

end ProductLine

end NeuralNet

end Englib

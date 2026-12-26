/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFloat.Defs

/-!
# The error of a softmax as run: definitions

The definitions of `Englib.Core.NeuralNet.SoftmaxError` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace SoftmaxError

open _root_.Englib.Float (Fmt)

/-- A bound on the distance of the inputs in the box `[l, u]` from the largest one. -/
def width (l u : List Rat) : Rat := lmax u + lmax (l.map (- ·))

/-- A bound on the relative error of each exponential as run, besides `c η`, for inputs within `W`
of the largest one: the difference is rounded, which moves its exponential by at most a factor
`e^(u W + η)`, and the library adds `c u`. -/
def relErr (F : Fmt) (c W : Rat) : Rat :=
  let g := expUp (F.u * W + F.eta)
  g - 1 + c * F.u * g

/-- A bound on the relative error of the sum of the `n` exponentials as run, the exact one being at
least 1. -/
def sumErr (F : Fmt) (c W : Rat) (n : Nat) : Rat :=
  let a := relErr F c W + n * (c * F.eta)
  a + softES F (n - 1) (1 + a)

/-- A bound on the error of each quotient, before its rounding. -/
def quotErr (F : Fmt) (c W : Rat) (n : Nat) : Rat :=
  (relErr F c W + c * F.eta + sumErr F c W n) / (1 - sumErr F c W n)

/-- **A bound on the error of every entry of a softmax of `n` inputs as run**, the largest input
subtracted first, with the exponential of declared accuracy `c`: the inputs are within `W` of the
largest one. -/
def total (P : Prec) (c W : Rat) (n : Nat) : Rat :=
  let q := quotErr P.acc c W n
  q + addErr P (1 + q)

/-- The conditions of `total`: accuracies at least 0, no overflow, and a sum that stays above 0. -/
def ok (P : Prec) (c W : Rat) (n : Nat) : Bool :=
  let F := P.acc
  let k := n - 1
  let a := relErr F c W + c * F.eta
  decide (0 ≤ c) && decide (0 ≤ F.u) && decide (0 ≤ F.eta) && decide (W ≤ F.max) &&
    decide (expUp (F.u * W + F.eta) ≤ F.max) && decide (k * F.u < 1) &&
    decide (softPn F k * (n * (1 + a) + k * F.eta) ≤ F.max) && decide (sumErr F c W n < 1) &&
    addOk P (1 + quotErr F c W n)

end SoftmaxError

end NeuralNet

end Englib

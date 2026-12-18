/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Log.Defs

/-!
# Ideal gases with heat capacities that change with temperature (NASA polynomials): definitions

The definitions of `Englib.Core.Gas` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Gas

/-- The NASA coefficients of one gas over one temperature range `[tlo, thi]` (kelvin):
`c_p/R = a₁ T⁻² + a₂ T⁻¹ + a₃ + a₄ T + a₅ T² + a₆ T³ + a₇ T⁴`, with the integration constants
`b₁` (enthalpy) and `b₂` (entropy). -/
structure Nasa7 where
  /-- Lowest temperature of the range, K. -/
  tlo : Rat
  /-- Highest temperature of the range, K. -/
  thi : Rat
  /-- Coefficient of `T⁻²`. -/
  a1 : Rat
  /-- Coefficient of `T⁻¹`. -/
  a2 : Rat
  /-- Constant term. -/
  a3 : Rat
  /-- Coefficient of `T`. -/
  a4 : Rat
  /-- Coefficient of `T²`. -/
  a5 : Rat
  /-- Coefficient of `T³`. -/
  a6 : Rat
  /-- Coefficient of `T⁴`. -/
  a7 : Rat
  /-- Integration constant of the enthalpy. -/
  b1 : Rat
  /-- Integration constant of the entropy. -/
  b2 : Rat
  deriving Repr

namespace Nasa7

variable (c : Nasa7)

/-- The temperature is in the range of the coefficients. -/
def InRange (T : Rat) : Prop := 0 < c.tlo ∧ c.tlo ≤ T ∧ T ≤ c.thi

instance (T : Rat) : Decidable (c.InRange T) := by unfold InRange; infer_instance

/-- `c_p/R` at a rational temperature, exactly. -/
def cpRQ (T : Rat) : Rat :=
  c.a1 / T ^ 2 + c.a2 / T + c.a3 + c.a4 * T + c.a5 * T ^ 2 + c.a6 * T ^ 3 + c.a7 * T ^ 4

/-- The part of `H/R` without the logarithm. -/
def hRPoly (T : Rat) : Rat :=
  -c.a1 / T + c.a3 * T + c.a4 * T ^ 2 / 2 + c.a5 * T ^ 3 / 3 + c.a6 * T ^ 4 / 4 +
    c.a7 * T ^ 5 / 5 + c.b1

/-- The part of `S°/R` without the logarithm. -/
def sRPoly (T : Rat) : Rat :=
  -c.a1 / (2 * T ^ 2) - c.a2 / T + c.a4 * T + c.a5 * T ^ 2 / 2 + c.a6 * T ^ 3 / 3 +
    c.a7 * T ^ 4 / 4 + c.b2

/-- `a · [lo, hi]`, as an interval. -/
def scaleLo (a lo hi : Rat) : Rat := if 0 ≤ a then a * lo else a * hi

/-- `a · [lo, hi]`, as an interval. -/
def scaleHi (a lo hi : Rat) : Rat := if 0 ≤ a then a * hi else a * lo

/-- The number of terms of the logarithm series used for the bounds. -/
def logTerms : Nat := 60

/-- Lower bound of `H/R` at a rational temperature. The model's `hRLo` (`hRLoQ_eq`); written by
hand. -/
def hRLoQ (T : Rat) : Rat :=
  c.hRPoly T + scaleLo c.a2 (LogBounds.loQ T (LogBounds.chooseQ T) logTerms)
    (LogBounds.hiQ T (LogBounds.chooseQ T) logTerms)

/-- Upper bound of `H/R` at a rational temperature. The model's `hRHi` (`hRHiQ_eq`); written by
hand. -/
def hRHiQ (T : Rat) : Rat :=
  c.hRPoly T + scaleHi c.a2 (LogBounds.loQ T (LogBounds.chooseQ T) logTerms)
    (LogBounds.hiQ T (LogBounds.chooseQ T) logTerms)

/-- Lower bound of `S°/R` at a rational temperature. The model's `sRLo` (`sRLoQ_eq`); written by
hand. -/
def sRLoQ (T : Rat) : Rat :=
  c.sRPoly T + scaleLo c.a3 (LogBounds.loQ T (LogBounds.chooseQ T) logTerms)
    (LogBounds.hiQ T (LogBounds.chooseQ T) logTerms)

/-- Upper bound of `S°/R` at a rational temperature. The model's `sRHi` (`sRHiQ_eq`); written by
hand. -/
def sRHiQ (T : Rat) : Rat :=
  c.sRPoly T + scaleHi c.a3 (LogBounds.loQ T (LogBounds.chooseQ T) logTerms)
    (LogBounds.hiQ T (LogBounds.chooseQ T) logTerms)

/-- The logarithm bounds can be used at `T`. The model's `LogOk` (`LogOkQ_eq`); written by
hand. -/
def LogOkQ (T : Rat) : Prop := LogBounds.OkQ T (LogBounds.chooseQ T)

instance (T : Rat) : Decidable (LogOkQ T) := by unfold LogOkQ LogBounds.OkQ; infer_instance

end Nasa7

end Gas

end Englib


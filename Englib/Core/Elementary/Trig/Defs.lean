/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Round.Defs
public import Englib.Core.Elementary.Factorial.Defs
public import Englib.Core.FixedPoint.Defs

/-!
# Exact bounds for sine, cosine and π: definitions

The definitions of `Englib.Core.Elementary.Trig` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace TrigBounds

/-- A fraction below `π`: `3.14159265358979323846` (Mathlib `Real.pi_gt_d20`). -/
def piLo : Rat := 314159265358979323846 / 10 ^ 20

/-- A fraction above `π`: `3.14159265358979323847` (Mathlib `Real.pi_lt_d20`). -/
def piHi : Rat := 314159265358979323847 / 10 ^ 20

/-- Number of Taylor terms. -/
def terms : Nat := 40

/-- Real and imaginary parts of `iᵐ`. -/
def ipow : Nat → Rat × Rat
  | 0 => (1, 0)
  | m + 1 => (-(ipow m).2, (ipow m).1)

/-- Precision of the series on fixed-point intervals: the grid `2⁻¹⁰⁰` (about `8·10⁻³¹`),
much finer than the error of the bounds (about `10⁻¹⁹`, from `piLo`). -/
def prec : Nat := 100

/-- Real and imaginary parts of `iᵐ`, as integers (the same as `ipow`). -/
def ipowZ : Nat → Int × Int
  | 0 => (1, 0)
  | m + 1 => (-(ipowZ m).2, (ipowZ m).1)

/-- The sums on fixed-point intervals, one term from the previous one, for an angle in `X`:
after `n` steps, an interval around the term `xⁿ / n!`, `iⁿ`, and intervals around the cosine
and sine sums of `n` terms. Each step rounds outward (`Fix.mul`, `Fix.divNat`), so the numbers
stay about `prec` bits long. -/
def fixSeries (X : Fix) : Nat → Fix × (Int × Int) × Fix × Fix
  | 0 => (Fix.ofInt prec 1, (1, 0), ⟨0, 0⟩, ⟨0, 0⟩)
  | n + 1 =>
    let p := fixSeries X n
    (Fix.divNat (Fix.mul prec p.1 X) (n + 1), (-p.2.1.2, p.2.1.1),
      Fix.add p.2.2.1 (Fix.scale p.2.1.1 p.1),
      Fix.add p.2.2.2 (Fix.scale p.2.1.2 p.1))

/-- A fraction near `x` (a floating-point guess), shifted by `shift` and kept to 12 decimals. -/
def guess (x shift : Float) : Rat := (((x + shift) * 1e12).floor.toInt64.toInt : Rat) / 10 ^ 12

/-- `c` as a floating-point number (for guesses only). The numerator and denominator are first cut
to about 60 bits, so that fractions with huge numbers do not overflow. -/
def toFloat (c : Rat) : Float :=
  let n := c.num.natAbs
  let sn := n.log2 - 60
  let sd := c.den.log2 - 60
  let f := (Float.ofNat (n >>> sn) / Float.ofNat (c.den >>> sd)).scaleB ((sn : Int) - sd)
  if c.num < 0 then -f else f

/-- A guess below `arctan c`. -/
def atanGuessLo (c : Rat) : Rat := guess (Float.atan (toFloat c)) (-1e-9)

/-- A guess above `arctan c`. -/
def atanGuessHi (c : Rat) : Rat := guess (Float.atan (toFloat c)) 1e-9

/-- A guess below `arcsin c`. -/
def asinGuessLo (c : Rat) : Rat := guess (Float.asin (toFloat c)) (-1e-9)

/-- A guess above `arcsin c`. -/
def asinGuessHi (c : Rat) : Rat := guess (Float.asin (toFloat c)) 1e-9

end TrigBounds

end Englib

namespace Englib

namespace TrigBounds

/-- Taylor sum of `cos r`: the real part of `∑ (r i)ᵐ / m!`.
Over `Rat`, the model's `cosSum` (`cosSumQ_eq`). -/
def cosSumQ (r : Rat) : Rat :=
  (List.ofFn fun (j : Fin terms) => (fun m : Nat => r ^ m / fact m * (ipow m).1) j).sum

/-- Taylor sum of `sin r`: the imaginary part of `∑ (r i)ᵐ / m!`.
Over `Rat`, the model's `sinSum` (`sinSumQ_eq`). -/
def sinSumQ (r : Rat) : Rat :=
  (List.ofFn fun (j : Fin terms) => (fun m : Nat => r ^ m / fact m * (ipow m).2) j).sum

/-- Error bound of both sums: `2 |r|ⁿ / n!`. Over `Rat`, the model's `tail` (`tailQ_eq`). -/
def tailQ (r : Rat) : Rat := (r).abs ^ terms / fact terms * 2

/-- Number of whole turns in `c` (nearest whole number to `c / (2 piLo)`).
Over `Rat`, the model's `turns` (`turnsQ_eq`). -/
def turnsQ (c : Rat) : Int := Englib.roundQ (c / (2 * piLo))

/-- `c` minus its whole turns, measured with `piLo`.
Over `Rat`, the model's `reduce` (`reduceQ_eq`). -/
def reduceQ (c : Rat) : Rat := c - turnsQ c * (2 * piLo)

/-- Error added by measuring the turns with `piLo`: `2 |k| (piHi − piLo)`.
Over `Rat`, the model's `turnError` (`turnErrorQ_eq`). -/
def turnErrorQ (c : Rat) : Rat := 2 * ((turnsQ c : Rat)).abs * (piHi - piLo)

/-- The reduced angle is small enough for the sums.
Over `Rat`, the model's `small` (`smallQ_eq`). -/
def smallQ (c : Rat) : Bool := decide ((reduceQ c).abs / (terms + 1) ≤ 1 / 2)

/-- A value and an error bound from an interval `S` that holds a sum, and an error `e` of the
sum: the lower end of `S` and, on the grid, its width plus `e` rounded up.
Over `Rat`, the model's `fromFix` (`fromFixQ_eq`). -/
def fromFixQ (S : Fix) (e : Rat) : Rat × Rat :=
  ((S.lo : Rat) / 2 ^ prec, ((S.hi - S.lo + (-(-(e * 2 ^ prec)).floor) : Int) : Rat) / 2 ^ prec)

/-- Sine and cosine of `c`, each a value and an error bound, from one series on fixed-point
intervals (`((0, 1), (0, 1))` when the angle is not small enough).
Over `Rat`, the model's `sinCos` (`sinCosQ_eq`). -/
def sinCosQ (c : Rat) : (Rat × Rat) × (Rat × Rat) :=
  if smallQ c then
    let r := reduceQ c
    let s := fixSeries (Fix.ofRat prec r) terms
    let e := tailQ r + turnErrorQ c
    (fromFixQ s.2.2.2 e, fromFixQ s.2.2.1 e)
  else ((0, 1), (0, 1))

/-- Sine of `c`: a value and an error bound (`(sinCos c).1`).
Over `Rat`, the model's `sinApprox` (`sinApproxQ_eq`). -/
def sinApproxQ (c : Rat) : Rat × Rat := (sinCosQ c).1

/-- Cosine of `c`: a value and an error bound (`(sinCos c).2`).
Over `Rat`, the model's `cosApprox` (`cosApproxQ_eq`). -/
def cosApproxQ (c : Rat) : Rat × Rat := (sinCosQ c).2

/-- A fraction below `sin g`. Over `Rat`, the model's `sinLo` (`sinLoQ_eq`). -/
def sinLoQ (g : Rat) : Rat := (sinApproxQ g).1 - (sinApproxQ g).2

/-- A fraction above `sin g`. Over `Rat`, the model's `sinHi` (`sinHiQ_eq`). -/
def sinHiQ (g : Rat) : Rat := (sinApproxQ g).1 + (sinApproxQ g).2

/-- A fraction below `cos g`. Over `Rat`, the model's `cosLo` (`cosLoQ_eq`). -/
def cosLoQ (g : Rat) : Rat := (cosApproxQ g).1 - (cosApproxQ g).2

/-- A fraction above `cos g`. Over `Rat`, the model's `cosHi` (`cosHiQ_eq`). -/
def cosHiQ (g : Rat) : Rat := (cosApproxQ g).1 + (cosApproxQ g).2

/-- `g` is shown below `arctan c`. Over `Rat`, the model's `tanBelow` (`tanBelowQ_eq`). -/
def tanBelowQ (g c : Rat) : Prop :=
  (g).abs < piLo / 2 ∧ sinHiQ g ≤ c * (if 0 ≤ c then cosLoQ g else cosHiQ g)

/-- `g` is shown above `arctan c`. Over `Rat`, the model's `tanAbove` (`tanAboveQ_eq`). -/
def tanAboveQ (g c : Rat) : Prop :=
  (g).abs < piLo / 2 ∧ c * (if 0 ≤ c then cosHiQ g else cosLoQ g) ≤ sinLoQ g

instance (g c : Rat) : Decidable (tanBelowQ g c) := by unfold tanBelowQ; infer_instance

instance (g c : Rat) : Decidable (tanAboveQ g c) := by unfold tanAboveQ; infer_instance

/-- A fraction below `arctan c` (checked; `−piHi / 2` when the check fails).
Over `Rat`, the model's `atanLo` (`atanLoQ_eq`). -/
def atanLoQ (c : Rat) : Rat := if tanBelowQ (atanGuessLo c) c then atanGuessLo c else -(piHi / 2)

/-- A fraction above `arctan c` (checked; `piHi / 2` when the check fails).
Over `Rat`, the model's `atanHi` (`atanHiQ_eq`). -/
def atanHiQ (c : Rat) : Rat := if tanAboveQ (atanGuessHi c) c then atanGuessHi c else piHi / 2

/-- `g` is shown below `arcsin c`. Over `Rat`, the model's `sinBelow` (`sinBelowQ_eq`). -/
def sinBelowQ (g c : Rat) : Prop := (g).abs ≤ piLo / 2 ∧ sinHiQ g ≤ c

/-- `g` is shown above `arcsin c`. Over `Rat`, the model's `sinAbove` (`sinAboveQ_eq`). -/
def sinAboveQ (g c : Rat) : Prop := (g).abs ≤ piLo / 2 ∧ c ≤ sinLoQ g

instance (g c : Rat) : Decidable (sinBelowQ g c) := by unfold sinBelowQ; infer_instance

instance (g c : Rat) : Decidable (sinAboveQ g c) := by unfold sinAboveQ; infer_instance

/-- A fraction below `arcsin c` (checked; `−piHi / 2` when the check fails).
Over `Rat`, the model's `asinLo` (`asinLoQ_eq`). -/
def asinLoQ (c : Rat) : Rat := if sinBelowQ (asinGuessLo c) c then asinGuessLo c else -(piHi / 2)

/-- A fraction above `arcsin c` (checked; `piHi / 2` when the check fails).
Over `Rat`, the model's `asinHi` (`asinHiQ_eq`). -/
def asinHiQ (c : Rat) : Rat := if sinAboveQ (asinGuessHi c) c then asinGuessHi c else piHi / 2

end TrigBounds

end Englib

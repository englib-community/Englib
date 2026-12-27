/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Exp.Defs
public import Englib.Core.Elementary.Trig.Defs
public import Englib.Core.Table.Defs
public import Englib.Core.Table.TwoInputs.Defs
public import Englib.Core.Table.Curve.Defs
public import Englib.Core.Table.CurveTwoInputs.Defs
public import Englib.Core.Interval.Defs

/-!
# Formulas with uncertain inputs: definitions

The definitions of `Englib.Core.Formula` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- Formulas over numbered inputs. -/
inductive Formula where
  /-- Input number `i`. -/
  | var (i : Nat)
  /-- A rational constant. -/
  | const (q : Rat)
  /-- Sum. -/
  | add (a b : Formula)
  /-- Difference. -/
  | sub (a b : Formula)
  /-- Product. -/
  | mul (a b : Formula)
  /-- Quotient. -/
  | div (a b : Formula)
  /-- Opposite. -/
  | neg (a : Formula)
  /-- Whole power. -/
  | pow (a : Formula) (n : Nat)
  /-- Square root. -/
  | sqrt (a : Formula)
  /-- Exponential `eˣ`. -/
  | exp (a : Formula)
  /-- Natural logarithm. -/
  | log (a : Formula)
  /-- The number `π`. -/
  | pi
  /-- Sine (radians). -/
  | sin (a : Formula)
  /-- Cosine (radians). -/
  | cos (a : Formula)
  /-- A table of points `(x, y)` read at `a` by linear interpolation. -/
  | table (a : Formula) (pts : List (Rat × Rat))
  /-- A table of two inputs read at `(a, b)`: rows `(y, points along x)`, each row read at `a`
  by linear interpolation, then a straight line between rows at `b`. -/
  | table2 (a b : Formula) (rows : List (Rat × List (Rat × Rat)))
  /-- A table of points `(x, y, slope)` read at `a` on a smooth curve (cubic Hermite). -/
  | curve (a : Formula) (pts : List (Rat × Rat × Rat))
  /-- A table of two inputs read at `(a, b)` on smooth curves (`Englib.Core.Table.CurveTwoInputs`):
  rows `(y, values along x, slopes along y)`, each a curve table along `x`, and a cubic between
  rows. -/
  | curve2 (a b : Formula) (rows : List (Rat × List (Rat × Rat × Rat) × List (Rat × Rat × Rat)))
  /-- Arctangent (radians). -/
  | atan (a : Formula)
  /-- Arcsine (radians), for an argument in `[−1, 1]`. -/
  | asin (a : Formula)
  /-- The smaller of two values. -/
  | minOf (a b : Formula)
  /-- The greater of two values. -/
  | maxOf (a b : Formula)
  /-- Size without sign, `|a|`. -/
  | absOf (a : Formula)
  deriving Repr, Inhabited

namespace Formula

/-- A rational number at most `√a` (`10⁻⁹` below, for `a ≥ 0`). -/
def sqrtLo (a : Rat) : Rat := (Nat.sqrt (a * 10 ^ 18).floor.toNat : Rat) / 10 ^ 9

/-- A rational number at least `√b` (`10⁻⁹` above). -/
def sqrtHi (b : Rat) : Rat := (Nat.sqrt (-(-(b * 10 ^ 18)).floor).toNat + 1 : Rat) / 10 ^ 9

/-- Interval of a square root, checked by squaring the ends. -/
def sqrtI (I : Interval Rat) : Option (Interval Rat) :=
  if 0 ≤ I.lo ∧ 0 ≤ sqrtLo I.lo ∧ sqrtLo I.lo ^ 2 ≤ I.lo ∧ 0 ≤ sqrtHi I.hi ∧
      I.hi ≤ sqrtHi I.hi ^ 2 then some ⟨sqrtLo I.lo, sqrtHi I.hi⟩
  else none

/-- Centre of an interval, rounded down to 20 decimals (to keep the fractions small). -/
def center (I : Interval Rat) : Rat := ((I.lo + I.hi) / 2 * 10 ^ 20).floor / 10 ^ 20

/-- The interval `value ± (error + e)`, cut to `[−1, 1]` (`p` is the value and its error). -/
def trigAt (p : Rat × Rat) (e : Rat) : Interval Rat :=
  ⟨max (-1) (p.1 - (p.2 + e)), min 1 (p.1 + (p.2 + e))⟩

/-- Interval of `sin` or `cos`: the value at the centre, its error, plus the distance to the
ends (both functions change by at most the change of the angle), cut to `[−1, 1]`. -/
def trigI (approx : Rat → Rat × Rat) (I : Interval Rat) : Interval Rat :=
  trigAt (approx (center I)) (max (I.hi - center I) (center I - I.lo))

/-- Largest distance from the centre to an end. -/
def radius (I : Interval Rat) : Rat := max (I.hi - center I) (center I - I.lo)

/-- The interval `value ± error`. -/
def ball (p : Rat × Rat) : Interval Rat := ⟨p.1 - p.2, p.1 + p.2⟩

/-- Range of `cos h` for `|h| ≤ r`: `[1 − r²/2, 1]`. -/
def hcos (r : Rat) : Interval Rat := ⟨1 - r ^ 2 / 2, 1⟩

/-- Range of `sin h` for `|h| ≤ r`: `[−r, r]`. -/
def hsin (r : Rat) : Interval Rat := ⟨-r, r⟩

/-- The overlap of two intervals. -/
def meet (I J : Interval Rat) : Interval Rat := ⟨max I.lo J.lo, min I.hi J.hi⟩

/-- Interval of the smaller of two values: the smaller of the low ends and of the high ends. -/
def minI (I J : Interval Rat) : Interval Rat := ⟨min I.lo J.lo, min I.hi J.hi⟩

/-- Interval of the greater of two values: the greater of the low ends and of the high ends. -/
def maxI (I J : Interval Rat) : Interval Rat := ⟨max I.lo J.lo, max I.hi J.hi⟩

/-- Interval of `|y|` for `y` in `I`: never below 0. -/
def absI (I : Interval Rat) : Interval Rat := ⟨max 0 (max I.lo (-I.hi)), max (-I.lo) I.hi⟩

/-- The range `I` is within the limits. -/
def Within (low high : Option Rat) (I : Interval Rat) : Prop :=
  (∀ l ∈ low, l ≤ I.lo) ∧ ∀ u ∈ high, I.hi ≤ u

instance (low high : Option Rat) (I : Interval Rat) : Decidable (Within low high I) := by
  unfold Within
  infer_instance

/-- The two halves of a range. -/
def halves (I : Interval Rat) : Interval Rat × Interval Rat :=
  (⟨I.lo, (I.lo + I.hi) / 2⟩, ⟨(I.lo + I.hi) / 2, I.hi⟩)

/-- The input with the widest range (a choice only; any choice is correct). -/
def widest (box : Array (Interval Rat)) : Nat :=
  ((List.range box.size).foldl (fun (best : Nat × Rat) i =>
    let w := (box.getD i ⟨0, 0⟩).hi - (box.getD i ⟨0, 0⟩).lo
    if best.2 < w then (i, w) else best) (0, -1)).1

end Formula

end Englib

namespace Englib

namespace Formula

/-- A fraction near `log q`, found in floating point (a guess; it is checked afterwards). -/
def logGuess (q : Rat) (shift : Float) : Rat :=
  let f := Float.log (TrigBounds.toFloat q) + shift
  ((f * 1e12).floor.toInt64.toInt : Rat) / 10 ^ 12

end Formula

end Englib

namespace Englib

namespace Formula

/-- Interval of a power, by repeated products. Over `Rat`, the model's `powMul` (`powMulQ_eq`). -/
def powMulQ (I : Interval Rat) : Nat → Interval Rat
  | 0 => Interval.constQ 1
  | n + 1 => Interval.mulQ (powMulQ I n) I

/-- Interval of a power. An even power of a range that holds both signs is never below 0: it goes
from 0 to the larger power of the two ends (repeated products would give a range that dips below
0). Otherwise by repeated products. Over `Rat`, the model's `powI` (`powIQ_eq`). -/
def powIQ (I : Interval Rat) (n : Nat) : Interval Rat :=
  if n % 2 = 0 ∧ I.lo < 0 ∧ 0 < I.hi then ⟨0, max (I.lo ^ n) (I.hi ^ n)⟩ else powMulQ I n

/-- Interval of a quotient: needs a divisor interval that lies on one side of 0.
Over `Rat`, the model's `divI` (`divIQ_eq`). -/
def divIQ (I J : Interval Rat) : Option (Interval Rat) :=
  if 0 < J.lo then some (Interval.divQ I J)
  else if J.hi < 0 then some (Interval.negQ (Interval.divQ I (Interval.negQ J)))
  else none

/-- Interval of an exponential (`exp` grows, so the ends give the bounds).
Over `Rat`, the model's `expI` (`expIQ_eq`). -/
def expIQ (I : Interval Rat) : Interval Rat := ⟨ExpBounds.expLoQ I.lo, ExpBounds.expHiQ I.hi⟩

/-- Interval of a logarithm, for a positive interval. The ends are guessed in floating point and
checked with `ExpBounds`. Over `Rat`, the model's `logI` (`logIQ_eq`). -/
def logIQ (I : Interval Rat) : Option (Interval Rat) :=
  if 0 < I.lo ∧ ExpBounds.expHiQ (logGuess I.lo (-1e-9)) ≤ I.lo ∧
      I.hi ≤ ExpBounds.expLoQ (logGuess I.hi 1e-9 + 1 / 10 ^ 12) then
    some ⟨logGuess I.lo (-1e-9), logGuess I.hi 1e-9 + 1 / 10 ^ 12⟩
  else none

/-- Interval of `sin (c + h)` for `|h| ≤ r`, by `sin c cos h + cos c sin h`. It is tight near
the top and bottom of the sine wave, where the bound by the change of angle is loose.
Over `Rat`, the model's `sinAt` (`sinAtQ_eq`). -/
def sinAtQ (c r : Rat) : Interval Rat :=
  Interval.addQ (Interval.mulQ (ball (TrigBounds.sinApproxQ c)) (hcos r))
    (Interval.mulQ (ball (TrigBounds.cosApproxQ c)) (hsin r))

/-- Interval of `cos (c + h)` for `|h| ≤ r`, by `cos c cos h − sin c sin h`.
Over `Rat`, the model's `cosAt` (`cosAtQ_eq`). -/
def cosAtQ (c r : Rat) : Interval Rat :=
  Interval.subQ (Interval.mulQ (ball (TrigBounds.cosApproxQ c)) (hcos r))
    (Interval.mulQ (ball (TrigBounds.sinApproxQ c)) (hsin r))

/-- Interval of `sin` on `I`: the overlap of `trigI` and `sinAt`, with the sine and cosine of the
centre computed once (`TrigBounds.sinCos`); equal to that overlap by definition (`sinI_eq`).
Over `Rat`, the model's `sinI` (`sinIQ_eq`). -/
def sinIQ (I : Interval Rat) : Interval Rat :=
  let p := TrigBounds.sinCosQ (center I)
  let r := radius I
  meet (trigAt p.1 r)
    (Interval.addQ (Interval.mulQ (ball p.1) (hcos r)) (Interval.mulQ (ball p.2) (hsin r)))

/-- Interval of `cos` on `I`: the overlap of `trigI` and `cosAt`, with the sine and cosine of the
centre computed once; equal to that overlap by definition (`cosI_eq`).
Over `Rat`, the model's `cosI` (`cosIQ_eq`). -/
def cosIQ (I : Interval Rat) : Interval Rat :=
  let p := TrigBounds.sinCosQ (center I)
  let r := radius I
  meet (trigAt p.2 r)
    (Interval.subQ (Interval.mulQ (ball p.2) (hcos r)) (Interval.mulQ (ball p.1) (hsin r)))

/-- Interval of `arctan` (it grows, so the ends give the bounds).
Over `Rat`, the model's `atanI` (`atanIQ_eq`). -/
def atanIQ (I : Interval Rat) : Interval Rat := ⟨TrigBounds.atanLoQ I.lo, TrigBounds.atanHiQ I.hi⟩

/-- Interval of `arcsin`, for a range within `[−1, 1]` (it grows, so the ends give the
bounds). Over `Rat`, the model's `asinI` (`asinIQ_eq`). -/
def asinIQ (I : Interval Rat) : Option (Interval Rat) :=
  if -1 ≤ I.lo ∧ I.hi ≤ 1 then some ⟨TrigBounds.asinLoQ I.lo, TrigBounds.asinHiQ I.hi⟩ else none

/-- Interval of a table read on `I`: needs sorted points that cover `I` (no reading outside the
table). Over `Rat`, the model's `tableI` (`tableIQ_eq`). -/
def tableIQ (pts : List (Rat × Rat)) (I : Interval Rat) : Option (Interval Rat) :=
  if Table.SortedQ pts ∧ Table.covers pts I.lo I.hi = true then
    some ⟨Table.rangeLoQ pts I.lo I.hi, Table.rangeHiQ pts I.lo I.hi⟩
  else none

/-- Interval of a table of two inputs read on `I × J`: needs sorted rows that cover `I × J` (no
reading outside the table). Over `Rat`, the model's `table2I` (`table2IQ_eq`). -/
def table2IQ (rows : List (Rat × List (Rat × Rat))) (I J : Interval Rat) : Option (Interval Rat) :=
  if Table2.SortedQ rows ∧ Table2.covers rows I.lo I.hi J.lo J.hi = true then
    some ⟨Table2.rangeLoQ rows I.lo I.hi J.lo J.hi, Table2.rangeHiQ rows I.lo I.hi J.lo J.hi⟩
  else none

/-- Interval of a curve table read on `I`: needs a sorted table that covers `I` (no reading
outside the table). Over `Rat`, the model's `curveI` (`curveIQ_eq`). -/
def curveIQ (pts : List (Rat × Rat × Rat)) (I : Interval Rat) : Option (Interval Rat) :=
  if Curve.SortedQ pts ∧ Curve.covers pts I.lo I.hi = true then
    some ⟨Curve.rangeLoQ pts I.lo I.hi, Curve.rangeHiQ pts I.lo I.hi⟩
  else none

/-- Interval of a two-input curve table read on `I × J`: needs sorted rows that cover `I × J`
(no reading outside the table). Over `Rat`, the model's `curve2I` (`curve2IQ_eq`). -/
def curve2IQ (rows : Curve2.Rows) (I J : Interval Rat) : Option (Interval Rat) :=
  if Curve2.SortedQ rows ∧ Curve2.covers rows I.lo I.hi J.lo J.hi = true then
    some ⟨Curve2.vLoQ rows I.lo I.hi J.lo J.hi, Curve2.vHiQ rows I.lo I.hi J.lo J.hi⟩
  else none

/-- Interval enclosure of a formula, from one interval per input.
Over `Rat`, the model's `enclose` (`encloseQ_eq`). -/
def encloseQ (box : Array (Interval Rat)) : Formula → Option (Interval Rat)
  | var i => box[i]?
  | const q => some (Interval.constQ q)
  | add a b =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => some (Interval.addQ I J)
    | _, _ => none
  | sub a b =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => some (Interval.subQ I J)
    | _, _ => none
  | mul a b =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => some (Interval.mulQ I J)
    | _, _ => none
  | div a b =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => divIQ I J
    | _, _ => none
  | neg a =>
    match encloseQ box a with
    | some I => some (Interval.negQ I)
    | none => none
  | pow a n =>
    match encloseQ box a with
    | some I => some (powIQ I n)
    | none => none
  | sqrt a =>
    match encloseQ box a with
    | some I => sqrtI I
    | none => none
  | exp a =>
    match encloseQ box a with
    | some I => some (expIQ I)
    | none => none
  | log a =>
    match encloseQ box a with
    | some I => logIQ I
    | none => none
  | pi => some ⟨TrigBounds.piLo, TrigBounds.piHi⟩
  | sin a =>
    match encloseQ box a with
    | some I => some (sinIQ I)
    | none => none
  | cos a =>
    match encloseQ box a with
    | some I => some (cosIQ I)
    | none => none
  | table a pts =>
    match encloseQ box a with
    | some I => tableIQ pts I
    | none => none
  | table2 a b rows =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => table2IQ rows I J
    | _, _ => none
  | curve a pts =>
    match encloseQ box a with
    | some I => curveIQ pts I
    | none => none
  | curve2 a b rows =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => curve2IQ rows I J
    | _, _ => none
  | atan a =>
    match encloseQ box a with
    | some I => some (atanIQ I)
    | none => none
  | asin a =>
    match encloseQ box a with
    | some I => asinIQ I
    | none => none
  | minOf a b =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => some (minI I J)
    | _, _ => none
  | maxOf a b =>
    match encloseQ box a, encloseQ box b with
    | some I, some J => some (maxI I J)
    | _, _ => none
  | absOf a =>
    match encloseQ box a with
    | some I => some (absI I)
    | none => none

/-- The range of `f` on the box is within the limits.
Over `Rat`, the model's `encloseOk` (`encloseOkQ_eq`). -/
def encloseOkQ (f : Formula) (low high : Option Rat) (box : Array (Interval Rat)) : Bool :=
  match encloseQ box f with
  | some I => decide (Within low high I)
  | none => false

/-- Width of the range of `f` on a box (`none` when there is no range).
Over `Rat`, the model's `widthOn` (`widthOnQ_eq`). -/
def widthOnQ (f : Formula) (box : Array (Interval Rat)) : Option Rat :=
  (encloseQ box f).map fun I => I.hi - I.lo

/-- Score of cutting input `i` in two: the larger width of the formula range on the two halves
(`none` when the input range is a single value or a half has no range).
Over `Rat`, the model's `splitScore` (`splitScoreQ_eq`). -/
def splitScoreQ (f : Formula) (box : Array (Interval Rat)) (i : Nat) : Option Rat :=
  match box[i]? with
  | some I =>
    if I.lo < I.hi then
      match widthOnQ f (box.set! i (halves I).1), widthOnQ f (box.set! i (halves I).2) with
      | some a, some b => some (max a b)
      | _, _ => none
    else none
  | none => none

/-- The input whose cut narrows the range of `f` most, with its score (`none` when no cut gives
a range). Over `Rat`, the model's `bestCut` (`bestCutQ_eq`). -/
def bestCutQ (f : Formula) (box : Array (Interval Rat)) : Option (Nat × Rat) :=
  (List.range box.size).foldl (fun (best : Option (Nat × Rat)) i =>
    match splitScoreQ f box i, best with
    | some s, some (_, b) => if s < b then some (i, s) else best
    | some s, none => some (i, s)
    | none, _ => best) none

/-- For a formula without a range on the box: the part to narrow first. It is the argument (the
divisor, for a quotient) of the innermost operation that is not defined on its whole range, such
as `a` in `√a` when the range of `a` goes below 0. Only the choice of cuts depends on it.
Over `Rat`, the model's `blocker` (`blockerQ_eq`). -/
def blockerQ (box : Array (Interval Rat)) : Formula → Formula
  | add a b | sub a b | mul a b | div a b | minOf a b | maxOf a b =>
    if (encloseQ box a).isNone then blockerQ box a else
    if (encloseQ box b).isNone then blockerQ box b else b
  | table2 a b _ | curve2 a b _ =>
    if (encloseQ box a).isNone then blockerQ box a else
    if (encloseQ box b).isNone then blockerQ box b else add a b
  | neg a | pow a _ | sqrt a | exp a | log a | sin a | cos a | table a _ | curve a _ | atan a
  | asin a | absOf a => if (encloseQ box a).isNone then blockerQ box a else a
  | var i => var i
  | const q => const q
  | pi => pi

/-- The input to cut: the one whose cut narrows the formula range most. When no cut gives a
range, the one whose cut narrows most the part that has to be narrowed first (`blocker`); the
widest range if there is none either. Any choice is sound; this one keeps the number of pieces
small. Over `Rat`, the model's `splitIndex` (`splitIndexQ_eq`). -/
def splitIndexQ (f : Formula) (box : Array (Interval Rat)) : Nat :=
  match bestCutQ f box with
  | some (i, _) => i
  | none =>
    match bestCutQ (blockerQ box f) box with
    | some (i, _) => i
    | none => widest box

/-- Check the limits on the box; if that fails, split the best range and check both halves,
up to `d` levels deep (at most `2ᵈ` pieces).
Over `Rat`, the model's `checkSplit` (`checkSplitQ_eq`). -/
def checkSplitQ (f : Formula) (low high : Option Rat) : Nat → Array (Interval Rat) → Bool
  | 0, box => encloseOkQ f low high box
  | d + 1, box =>
    encloseOkQ f low high box ||
      (if h : splitIndexQ f box < box.size then
        checkSplitQ f low high d (box.set (splitIndexQ f box)
            (halves box[splitIndexQ f box]).1 h) &&
          checkSplitQ f low high d (box.set (splitIndexQ f box) (halves box[splitIndexQ f box]).2 h)
      else false)

end Formula

end Englib

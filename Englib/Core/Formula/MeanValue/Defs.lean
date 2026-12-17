/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs
public import Englib.Core.Formula.Derivative.Defs
public import Englib.Core.Formula.Slope.Defs

/-!
# Tighter ranges from slopes (the mean-value form): definitions

The definitions of `Englib.Core.Formula.MeanValue` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Formula

/-- The middle of a range. -/
def mid (I : Interval Rat) : Rat := (I.lo + I.hi) / 2

end Formula

end Englib

namespace Englib

namespace Formula

/-- The box shrunk to its centre point. Over `Rat`, the model's `centreBox` (`centreBoxQ_eq`). -/
def centreBoxQ (box : Array (Interval Rat)) : Array (Interval Rat) :=
  box.map fun I => Interval.constQ (mid I)

/-- The sum, over the first `m` inputs, of slope range times (range − centre).
Over `Rat`, the model's `mvSum` (`mvSumQ_eq`). -/
def mvSumQ (box : Array (Interval Rat)) (f : Formula) : Nat → Option (Interval Rat)
  | 0 => some (Interval.constQ 0)
  | m + 1 =>
    match mvSumQ box f m, slopeQ box m f, box[m]? with
    | some A, some S, some I =>
      some (Interval.addQ A (Interval.mulQ S (Interval.subQ I (Interval.constQ (mid I)))))
    | _, _, _ => none

/-- **The mean-value range**: the range at the centre plus `Σₖ Sₖ · (Xₖ − cₖ)`.
Over `Rat`, the model's `mvEnclose` (`mvEncloseQ_eq`). -/
def mvEncloseQ (box : Array (Interval Rat)) (f : Formula) : Option (Interval Rat) :=
  match encloseQ (centreBoxQ box) f, mvSumQ box f box.size with
  | some F0, some A => some (Interval.addQ F0 A)
  | _, _ => none

/-- The best range: the usual one, cut down by the mean-value one when it exists.
Over `Rat`, the model's `encloseBest` (`encloseBestQ_eq`). -/
def encloseBestQ (box : Array (Interval Rat)) (f : Formula) : Option (Interval Rat) :=
  match encloseQ box f with
  | none => none
  | some I =>
    match mvEncloseQ box f with
    | some J => some (meet I J)
    | none => some I

/-- The range of `f` on the box is within the limits: first with the usual range (fast), then
with the best range. Over `Rat`, the model's `encloseOkMV` (`encloseOkMVQ_eq`). -/
def encloseOkMVQ (f : Formula) (low high : Option Rat) (box : Array (Interval Rat)) : Bool :=
  encloseOkQ f low high box ||
    match encloseBestQ box f with
    | some I => decide (Within low high I)
    | none => false

/-- `checkSplit` with the best range on each piece.
Over `Rat`, the model's `checkSplitMV` (`checkSplitMVQ_eq`). -/
def checkSplitMVQ (f : Formula) (low high : Option Rat) : Nat → Array (Interval Rat) → Bool
  | 0, box => encloseOkMVQ f low high box
  | d + 1, box =>
    encloseOkMVQ f low high box ||
      (if h : splitIndexQ f box < box.size then
        checkSplitMVQ f low high d (box.set (splitIndexQ f box)
            (halves box[splitIndexQ f box]).1 h) &&
          checkSplitMVQ f low high d
            (box.set (splitIndexQ f box) (halves box[splitIndexQ f box]).2 h)
      else false)

end Formula

end Englib

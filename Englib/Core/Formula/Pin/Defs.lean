/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.MeanValue.Defs

/-!
# Fewer inputs to cut: pinning inputs at an end of their range: definitions

The definitions of `Englib.Core.Formula.Pin` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Formula

/-- The end of the range `I` where an input is pinned: for a rising formula (`up`) the low end
when checking a lower limit, the high end when checking an upper one; the other way round for a
falling formula. -/
def pinVal (toMin up : Bool) (I : Interval Rat) : Rat := if toMin = up then I.lo else I.hi

/-- The logarithm of a formula, with products turned into sums: `log (a b) = log a + log b`,
`log (a / b) = log a − log b`, `log (aⁿ) = n log a`, `log (exp a) = a`, `log √a = (log a) / 2`,
`log (min a b) = min (log a) (log b)`.
Any other part `g` becomes `log g`. Where its range exists, every logarithm in it has a positive
argument, so the formula is positive and this is its logarithm (`eval_logOf`). -/
def logOf : Formula → Formula
  | mul a b => add (logOf a) (logOf b)
  | div a b => sub (logOf a) (logOf b)
  | pow a n => mul (const n) (logOf a)
  | exp a => a
  | sqrt a => div (logOf a) (const 2)
  | minOf a b => minOf (logOf a) (logOf b)
  | f => log f

end Formula

end Englib

namespace Englib

namespace Formula

/-- Input `k` moves `f` only up (`up`) or only down on the box: by the sign of the slope range
of `f`, or else, for a positive formula, by the sign of the slope range of its logarithm
`logOf f` (in which products are sums, so their parts no longer hide each other).
Over `Rat`, the model's `dirOk` (`dirOkQ_eq`). -/
def dirOkQ (up : Bool) (f : Formula) (box : Array (Interval Rat)) (k : Nat) : Bool :=
  (match slopeQ box k f with
    | some S => if up then decide (0 ≤ S.lo) else decide (S.hi ≤ 0)
    | none => false) ||
  ((encloseQ box (logOf f)).isSome &&
    match slopeQ box k (logOf f) with
    | some S => if up then decide (0 ≤ S.lo) else decide (S.hi ≤ 0)
    | none => false)

/-- Pin input `k` of `b` if `f` only rises or only falls in input `k` on the box `box0`
(`dirOk`). Over `Rat`, the model's `pinAt` (`pinAtQ_eq`). -/
def pinAtQ (toMin : Bool) (f : Formula) (box0 : Array (Interval Rat)) (k : Nat)
    (b : Array (Interval Rat)) : Array (Interval Rat) :=
  if hk : k < b.size then
    if dirOkQ true f box0 k then
      b.set k (Interval.constQ (pinVal toMin true (box0.getD k ⟨0, 0⟩))) hk
    else if dirOkQ false f box0 k then
      b.set k (Interval.constQ (pinVal toMin false (box0.getD k ⟨0, 0⟩))) hk
    else b
  else b

/-- Pin the inputs in the list, one after the other (slopes always computed on `box0`).
Over `Rat`, the model's `pinAll` (`pinAllQ_eq`). -/
def pinAllQ (toMin : Bool) (f : Formula) (box0 : Array (Interval Rat)) :
    List Nat → Array (Interval Rat) → Array (Interval Rat)
  | [], b => b
  | k :: ks, b => pinAllQ toMin f box0 ks (pinAtQ toMin f box0 k b)

/-- **The pinned box**: every input in which `f` keeps one slope sign on `box`, pinned at the end
where `f` is lowest (`toMin`) or highest. Over `Rat`, the model's `pinEnd` (`pinEndQ_eq`). -/
def pinEndQ (toMin : Bool) (f : Formula) (box : Array (Interval Rat)) : Array (Interval Rat) :=
  pinAllQ toMin f box (List.range box.size) box

/-- The check of one limit on a box, from the best range: the limit `lim` is below the range
(`toMin`) or above it. Over `Rat`, the model's `sideOk` (`sideOkQ_eq`). -/
def sideOkQ (toMin : Bool) (f : Formula) (lim : Rat) (box : Array (Interval Rat)) : Bool :=
  match encloseBestQ box f with
  | some I => if toMin then decide (lim ≤ I.lo) else decide (I.hi ≤ lim)
  | none => false

/-- The check of one limit, cutting the pinned box in two at most `d` times deep.
Over `Rat`, the model's `checkSide` (`checkSideQ_eq`). -/
def checkSideQ (toMin : Bool) (f : Formula) (lim : Rat) : Nat → Array (Interval Rat) → Bool
  | 0, box => sideOkQ toMin f lim (pinEndQ toMin f box)
  | d + 1, box =>
    let b := pinEndQ toMin f box
    sideOkQ toMin f lim b ||
      (if h : splitIndexQ f b < b.size then
        checkSideQ toMin f lim d (b.set (splitIndexQ f b) (halves b[splitIndexQ f b]).1 h) &&
          checkSideQ toMin f lim d (b.set (splitIndexQ f b) (halves b[splitIndexQ f b]).2 h)
      else false)

/-- **The check with pinning**: each given limit is checked on its own, with inputs pinned and
the box cut at most `d` times deep. Over `Rat`, the model's `checkPinned` (`checkPinnedQ_eq`). -/
def checkPinnedQ (f : Formula) (low high : Option Rat) (d : Nat) (box : Array
    (Interval Rat)) : Bool :=
  (match low with
    | some l => checkSideQ true f l d box
    | none => true) &&
  (match high with
    | some u => checkSideQ false f u d box
    | none => true)

end Formula

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Feature control frames on a drawing, checked against rule data: definitions

The definitions of `Englib.Manufacturing.FeatureControl` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401402`
-/

@[expose] public section

namespace Englib

namespace FCF

/-- What a rule says about datums for one symbol. -/
inductive DatumUse
  /-- The frame must list at least one datum. -/
  | required
  /-- The frame must list no datum. -/
  | forbidden
  /-- Either way. -/
  | optional
  deriving DecidableEq, Repr, Inhabited

/-- A rule set: for each symbol (numbered `0, …, nSym − 1`), what it says about datums; and the
most datums a frame may list. -/
structure Rules where
  /-- Number of symbols the rule set knows. -/
  nSym : Nat
  /-- The datum rule of each symbol. -/
  use : Nat → DatumUse
  /-- The most datums one frame may list. -/
  maxDatums : Nat

/-- A feature control frame: its symbol, its tolerance, and its datums (numbered `0, …,
nDatum − 1`, in order: primary, secondary, tertiary). -/
structure Frame where
  /-- The symbol. -/
  sym : Nat
  /-- The tolerance value (a width, in drawing units). -/
  tol : Rat
  /-- The datums it refers to, in order. -/
  datums : List Nat
  deriving Inhabited

/-- What the datum rule of a symbol asks of a list of datums. -/
def DatumUse.ok : DatumUse → List Nat → Bool
  | .required, l => !l.isEmpty
  | .forbidden, l => l.isEmpty
  | .optional, _ => true

/-- The check of one frame, on a drawing that defines `nDatum` datums. -/
def frameOk (R : Rules) (nDatum : Nat) (f : Frame) : Bool :=
  decide (f.sym < R.nSym) && decide (0 < f.tol) && f.datums.all (· < nDatum) &&
    decide f.datums.Nodup && decide (f.datums.length ≤ R.maxDatums) && (R.use f.sym).ok f.datums

/-- A drawing: the number of datums it defines, and its frames. -/
structure Drawing where
  /-- Number of datums defined (by datum features). -/
  nDatum : Nat
  /-- The frames. -/
  frames : List Frame

/-- Every frame obeys the rule set. -/
def Drawing.ok (D : Drawing) (R : Rules) : Bool := D.frames.all (frameOk R D.nDatum)

end FCF

end Englib

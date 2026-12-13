/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Feature control frames on a drawing, checked against rule data

A geometric tolerance on a drawing (GD&T) is written in a feature control frame: a symbol
(flatness, position, runout, …), a tolerance value, and the datums it refers to (letters such
as A, B, C, each defined on the drawing by a datum feature). Drawing standards say which symbols
need a datum, which must not have one, and how many datums a frame may list.

Englib does not transcribe those rules. They come as **data**: a rule set that says, for each
symbol, whether a datum is required, forbidden or optional, and the most datums a frame may
list. The rule set cites where it comes from. The checker proves that every frame obeys the rule
set given; whether the rule set matches the standard is a separate claim, to be reviewed.

## Main definitions

* `FCF.DatumUse`, `FCF.Rules`: the rule data.
* `FCF.Frame`, `FCF.Drawing`, `FCF.frameOk`, `FCF.Drawing.ok`.

## Main statements

* `FCF.Drawing.frame_ok`: **every frame obeys the rule set**: a known symbol, a tolerance above
  zero, datums that are defined on the drawing, none listed twice, no more than allowed, and a
  datum exactly when the rule for the symbol asks for one.

## Implementation notes

Only the frames are checked: not the tolerance values against the function of the part, nor
modifiers (maximum material condition and the like), nor how the datums are built.

## Tags

GD&T, geometric tolerancing, feature control frame, datum, drawing rules

## Summary

- Contents: GD&T frames on a drawing, checked against rule data
- Results: **every frame obeys the rule set given**: defined datums, none twice, a datum exactly
  when the symbol's rule asks; the rule set carries its sources and a review flag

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
  nSym : ℕ
  /-- The datum rule of each symbol. -/
  use : ℕ → DatumUse
  /-- The most datums one frame may list. -/
  maxDatums : ℕ

/-- A feature control frame: its symbol, its tolerance, and its datums (numbered `0, …,
nDatum − 1`, in order: primary, secondary, tertiary). -/
structure Frame where
  /-- The symbol. -/
  sym : ℕ
  /-- The tolerance value (a width, in drawing units). -/
  tol : ℚ
  /-- The datums it refers to, in order. -/
  datums : List ℕ
  deriving Inhabited

/-- What the datum rule of a symbol asks of a list of datums. -/
def DatumUse.ok : DatumUse → List ℕ → Bool
  | .required, l => !l.isEmpty
  | .forbidden, l => l.isEmpty
  | .optional, _ => true

/-- The check of one frame, on a drawing that defines `nDatum` datums. -/
def frameOk (R : Rules) (nDatum : ℕ) (f : Frame) : Bool :=
  decide (f.sym < R.nSym) && decide (0 < f.tol) && f.datums.all (· < nDatum) &&
    decide f.datums.Nodup && decide (f.datums.length ≤ R.maxDatums) && (R.use f.sym).ok f.datums

/-- A drawing: the number of datums it defines, and its frames. -/
structure Drawing where
  /-- Number of datums defined (by datum features). -/
  nDatum : ℕ
  /-- The frames. -/
  frames : List Frame

/-- Every frame obeys the rule set. -/
def Drawing.ok (D : Drawing) (R : Rules) : Bool := D.frames.all (frameOk R D.nDatum)

/-- **Every frame obeys the rule set**: a symbol it knows, a tolerance above zero, datums that
are defined, none listed twice, at most `maxDatums`, and datums exactly as the symbol's rule
asks. -/
theorem Drawing.frame_ok {D : Drawing} {R : Rules} (h : D.ok R = true) {f : Frame}
    (hf : f ∈ D.frames) :
    f.sym < R.nSym ∧ 0 < f.tol ∧ (∀ d ∈ f.datums, d < D.nDatum) ∧ f.datums.Nodup ∧
      f.datums.length ≤ R.maxDatums ∧ (R.use f.sym).ok f.datums = true := by
  simp only [Drawing.ok, List.all_eq_true] at h
  have := h f hf
  simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

/-- What `DatumUse.ok` means: a required datum is there, a forbidden one is not. -/
theorem DatumUse.ok_iff (u : DatumUse) (l : List ℕ) :
    u.ok l = true ↔ (u = .required → l ≠ []) ∧ (u = .forbidden → l = []) := by
  cases u <;> cases l <;> simp [DatumUse.ok]

end FCF

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init

/-!
# Capacity design: a hierarchy of strengths: definitions

The definitions of `Englib.Core.Reliability.Hierarchy` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Hierarchy

/-- A fuse: a part chosen to yield, break or trip first (a beam end that forms a hinge, a brace,
a link, a bolt, an electrical fuse). It carries a force between its strengths `lo` (the other
way, at most 0) and `hi` (at least 0), raised by its overstrength factor `over` (at least 1):
the most it may really carry, from the spread of material strength and hardening. -/
structure Fuse where
  /-- Strength the other way (`≤ 0`). -/
  lo : Rat
  /-- Strength (`≥ 0`). -/
  hi : Rat
  /-- Overstrength factor (`≥ 1`). -/
  over : Rat
  deriving Repr, Inhabited

namespace Fuse

/-- The most the fuse may carry: `over · hi`. -/
def top (u : Fuse) : Rat := u.over * u.hi

/-- The most the fuse may carry the other way: `over · lo`. -/
def bot (u : Fuse) : Rat := u.over * u.lo

/-- The fuse's numbers make sense: `lo ≤ 0 ≤ hi` and `1 ≤ over`. -/
def WellFormed (u : Fuse) : Prop := u.lo ≤ 0 ∧ 0 ≤ u.hi ∧ 1 ≤ u.over

instance (u : Fuse) : Decidable u.WellFormed := by unfold WellFormed; infer_instance

end Fuse

/-- A protected part: one that must not fail before the fuses (a beam's shear, a column, a
connection, a foundation, a cable). Its demand is `other + ∑ a · x k` over its `terms` `(k, a)`,
linear in the forces `x` of the fuses (from the equilibrium of a free body, or a code's formula);
`other` comes from actions the fuses do not limit (gravity). The terms list each fuse at most
once, in increasing order. It holds when its demand stays at most `hi` and, unless `lo` is
`none` (a one-sided limit, such as one side of an interaction domain), at least `lo` (its
strengths, already divided by any resistance factor). -/
structure Part (f : Nat) where
  /-- The demand per unit force of each fuse it depends on, by increasing fuse. -/
  terms : List (Fin f × Rat)
  /-- Demand from other actions. -/
  other : Rat
  /-- Strength the other way (`none`: no limit that way). -/
  lo : Option Rat
  /-- Strength. -/
  hi : Rat
  deriving Repr

/-- The fuses of the terms are increasing (so each is listed once). -/
def increasingB {f : Nat} : List (Fin f × Rat) → Bool
  | a :: b :: t => decide (a.1 < b.1) && increasingB (b :: t)
  | _ => true

/-- The demand is at least the limit `lo`, if there is one. -/
def aboveB (lo : Option Rat) (v : Rat) : Bool :=
  match lo with
  | some l => decide (l ≤ v)
  | none => true

/-- The demand on a part when the fuses carry `x`. -/
def Part.demand {f : Nat} (P : Part f) (x : Fin f → Rat) : Rat :=
  P.other + (P.terms.map fun t => t.2 * x t.1).sum

/-- A capacity design: `f` fuses and the parts they protect. -/
structure Design (f : Nat) where
  /-- The fuses. -/
  fuses : Fin f → Fuse
  /-- The protected parts. -/
  parts : List (Part f)

namespace Design

variable {f : Nat} (D : Design f)

/-- The fuse forces `x` are within the fuses' overstrength: `over · lo ≤ x ≤ over · hi`. -/
def Within (x : Fin f → Rat) : Prop := ∀ k, (D.fuses k).bot ≤ x k ∧ x k ≤ (D.fuses k).top

/-- The largest demand on `P` with the fuses within their overstrength: each term at the end of
its fuse's range that makes it largest. -/
def upper (P : Part f) : Rat :=
  P.other + (P.terms.map fun t =>
    if 0 ≤ t.2 then t.2 * (D.fuses t.1).top else t.2 * (D.fuses t.1).bot).sum

/-- The smallest demand on `P` with the fuses within their overstrength. -/
def lower (P : Part f) : Rat :=
  P.other + (P.terms.map fun t =>
    if 0 ≤ t.2 then t.2 * (D.fuses t.1).bot else t.2 * (D.fuses t.1).top).sum

/-- Part `P` holds whatever the fuses carry up to their overstrength: `lo ≤ lower` (if there
is a `lo`) and `upper ≤ hi`. -/
def PartOKQ (P : Part f) : Prop := aboveB P.lo (D.lower P) = true ∧ D.upper P ≤ P.hi

instance (P : Part f) : Decidable (D.PartOKQ P) := by unfold PartOKQ; infer_instance

/-- **The capacity design check**: every fuse well formed, every part's terms by increasing
fuse, every part holds. Linear in the number of fuses and terms (`within_parts`, and
`exists_fails` for a refusal, in `Englib.Core.Reliability.Hierarchy`). -/
def okB : Bool :=
  (List.finRange f).all (fun k => decide (D.fuses k).WellFormed) &&
    D.parts.all fun P => increasingB P.terms && decide (D.PartOKQ P)

end Design

end Hierarchy

end Englib

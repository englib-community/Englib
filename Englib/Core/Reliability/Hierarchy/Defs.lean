/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat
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

/-- **The check at given states**: every fuse well formed, every part's terms by increasing
fuse, every state within the fuses' overstrength, and every part holding at every state. A
weaker claim than `okB`, which covers every combination of fuse forces: here only the states
listed (for example the forces of the intended mechanism) are covered. -/
def statesOkB (xs : List (Fin f → Rat)) : Bool :=
  (List.finRange f).all (fun k => decide (D.fuses k).WellFormed) &&
    D.parts.all (fun P => increasingB P.terms) &&
    xs.all fun x => (List.finRange f).all (fun k =>
      decide ((D.fuses k).bot ≤ x k) && decide (x k ≤ (D.fuses k).top)) &&
      D.parts.all fun P => aboveB P.lo (P.demand x) && decide (P.demand x ≤ P.hi)

end Design

/-! ### Linear constraints on the fuse forces

Without constraints, a part must withstand every combination of fuse forces within the
overstrength: each fuse independently at either end of its range. Often the fuses cannot all
take their worst ends at once: an equilibrium ties them together (the shears of a storey's
fuses add up to the storey shear), a mechanism fixes their ratios, an analysis bounds a sum. A
linear constraint `lo ≤ ∑ a · x k ≤ hi` states such a tie, and the check then covers only the
fuse forces within the overstrength that satisfy every constraint.

The largest demand over these forces is a linear program. Its dual gives the proof: with a
multiplier `y` for each constraint, the demand is `∑ y · (constraint) + (what is left)`, the
first sum is bounded by the constraints' limits and what is left by the fuses' ranges. Any
multipliers give a valid bound (`constrained_parts`); those of an optimal dual solution give the
best one. -/

/-- A linear constraint on the fuse forces: `lo ≤ ∑ a · x k ≤ hi` over its `terms` `(k, a)`,
either limit possibly absent (`none`). The constraints are the user's (an equilibrium, a
mechanism, a bound from an analysis): the check covers only the forces that satisfy them all,
and is no better than they are. -/
structure Constraint (f : Nat) where
  /-- The factor of each fuse it involves. -/
  terms : List (Fin f × Rat)
  /-- Lower limit (`none`: no limit). -/
  lo : Option Rat
  /-- Upper limit (`none`: no limit). -/
  hi : Option Rat
  deriving Repr

instance {f : Nat} : Inhabited (Constraint f) := ⟨⟨[], none, none⟩⟩

/-- `∑ a · x k` over the terms `(k, a)`. -/
def termsValue {f : Nat} (ts : List (Fin f × Rat)) (x : Fin f → Rat) : Rat :=
  (ts.map fun t => t.2 * x t.1).sum

/-- Adjacent terms of the same fuse merged into one, their factors added. -/
def combine {f : Nat} : List (Fin f × Rat) → List (Fin f × Rat)
  | a :: b :: t =>
    if a.1 = b.1 then combine ((a.1, a.2 + b.2) :: t) else a :: combine (b :: t)
  | l => l
termination_by l => l.length

/-- The terms `ts` minus `y` times the terms of the constraint `cs[j]`, for each multiplier
`(j, y)` in `ys` (an index past the end stands for a constraint with no terms and no limits),
sorted by fuse and merged: what is left of a demand once the constraints have taken their
part. -/
def residual {f : Nat} (cs : Array (Constraint f)) (ts : List (Fin f × Rat))
    (ys : List (Nat × Rat)) : List (Fin f × Rat) :=
  combine ((ts ++ ys.flatMap fun m =>
      (cs.getD m.1 default).terms.map fun t => (t.1, -(m.2 * t.2))).mergeSort
    fun a b => decide (a.1 ≤ b.1))

/-- The largest value of `y` times the constraint's value that its limits allow: `y · hi` for
`y > 0`, `y · lo` for `y < 0`, `0` for `y = 0`; `none` if the limit needed is absent. -/
def Constraint.yUpper {f : Nat} (C : Constraint f) (y : Rat) : Option Rat :=
  if y = 0 then some 0 else if 0 < y then C.hi.map (y * ·) else C.lo.map (y * ·)

/-- The smallest value of `y` times the constraint's value that its limits allow: `y · lo` for
`y > 0`, `y · hi` for `y < 0`, `0` for `y = 0`; `none` if the limit needed is absent. -/
def Constraint.yLower {f : Nat} (C : Constraint f) (y : Rat) : Option Rat :=
  if y = 0 then some 0 else if 0 < y then C.lo.map (y * ·) else C.hi.map (y * ·)

/-- The sum of optional numbers; `none` if one of them is `none`. -/
def sumSome : List (Option Rat) → Option Rat
  | [] => some 0
  | o :: t => match o, sumSome t with
    | some a, some b => some (a + b)
    | _, _ => none

/-- The multipliers of a part: for its largest demand (`up`) and for its smallest (`down`),
each a list of `(constraint index, multiplier)`. -/
structure Mult where
  /-- Multipliers bounding the demand from above. -/
  up : List (Nat × Rat)
  /-- Multipliers bounding the demand from below. -/
  down : List (Nat × Rat)
  deriving Repr, Inhabited

namespace Design

variable {f : Nat} (D : Design f)

/-- The largest value of `∑ a · x k` over the terms with the fuses within their overstrength. -/
def boxUpper (ts : List (Fin f × Rat)) : Rat :=
  (ts.map fun t => if 0 ≤ t.2 then t.2 * (D.fuses t.1).top else t.2 * (D.fuses t.1).bot).sum

/-- The smallest value of `∑ a · x k` over the terms with the fuses within their overstrength. -/
def boxLower (ts : List (Fin f × Rat)) : Rat :=
  (ts.map fun t => if 0 ≤ t.2 then t.2 * (D.fuses t.1).bot else t.2 * (D.fuses t.1).top).sum

/-- An upper bound on the demand on `P` over the fuse forces within the overstrength that
satisfy the constraints `cs`, from the multipliers `ys`: `other + ∑ yUpper + boxUpper
(residual)`; `none` if a multiplier needs a limit its constraint does not have. -/
def cUpper (cs : Array (Constraint f)) (P : Part f) (ys : List (Nat × Rat)) : Option Rat :=
  (sumSome (ys.map fun m => (cs.getD m.1 default).yUpper m.2)).map fun s =>
    P.other + s + D.boxUpper (residual cs P.terms ys)

/-- A lower bound on the demand on `P` over the same forces, from the multipliers `ys`. -/
def cLower (cs : Array (Constraint f)) (P : Part f) (ys : List (Nat × Rat)) : Option Rat :=
  (sumSome (ys.map fun m => (cs.getD m.1 default).yLower m.2)).map fun s =>
    P.other + s + D.boxLower (residual cs P.terms ys)

/-- Part `P` holds with the multipliers `m`: the upper bound is at most `hi` and, if the part
has a limit `lo`, the lower bound is at least `lo`. -/
def multOkB (cs : Array (Constraint f)) (P : Part f) (m : Mult) : Bool :=
  (match D.cUpper cs P m.up with
    | some u => decide (u ≤ P.hi)
    | none => false) &&
  (match P.lo with
    | none => true
    | some l => match D.cLower cs P m.down with
      | some w => decide (l ≤ w)
      | none => false)

/-- **The check with constraints**: every fuse well formed, one set of multipliers per part,
and every part holding with its multipliers (`constrained_parts`, in
`Englib.Core.Reliability.Hierarchy`). Linear in the size of the terms of the parts and of the
constraints each part uses, times a logarithm for the sorting. -/
def constrainedOkB (cs : Array (Constraint f)) (ms : List Mult) : Bool :=
  (List.finRange f).all (fun k => decide (D.fuses k).WellFormed) &&
    ms.length == D.parts.length &&
    (D.parts.zip ms).all fun pm => D.multOkB cs pm.1 pm.2

end Design

/-! ### Demands amplified by the overstrength of a group of fuses

Seismic codes often protect a part by amplifying the seismic part of its demand by the ratio Ω
of the strength to the design force of the fuses of the same group (the smallest over the
group), times a factor `k` (for example the code's overstrength factor), with a lower limit and
an upper limit on the result. The code, its clause and its factors are the user's; here the
arithmetic is exact. -/

/-- A fuse of an amplified group: its resistance `R` (its strength, times its overstrength
factor when the group asks for it), the design force `F` on it, and the part `F0` of that force
from other actions (gravity), so that `(R − F0) / F` is its ratio of strength to force. -/
structure AmpFuse where
  /-- Resistance. -/
  R : Rat
  /-- Design force. -/
  F : Rat
  /-- Part of the force from other actions. -/
  F0 : Rat
  deriving Repr

/-- The ratio `(R − F0) / F` of a fuse. -/
def AmpFuse.ratio (u : AmpFuse) : Rat := (u.R - u.F0) / u.F

/-- `Ω`: the smallest ratio over the fuses with `F > 0`; `none` if there is none. -/
def omegaOf : List AmpFuse → Option Rat
  | [] => none
  | u :: t =>
    if 0 < u.F then some (match omegaOf t with | some w => min u.ratio w | none => u.ratio)
    else omegaOf t

/-- A part protected by an amplified group: its strengths `lo` (none: no limit that way) and
`hi`, the demand `base` from other actions, the demand `load` from the action that the factor
amplifies, and its own factor (default: the group's `k`). -/
structure AmpPart where
  /-- Strength the other way (`none`: no limit that way). -/
  lo : Option Rat
  /-- Strength. -/
  hi : Rat
  /-- Demand from other actions. -/
  base : Rat
  /-- Demand that the factor amplifies. -/
  load : Rat
  /-- The part's own factor (default: the group's). -/
  factor : Option Rat
  deriving Repr

/-- An amplified group: its factor `k`, the lower limit of `Ω` (`omegaMin`), the upper limit of
the amplification (`cap`), its fuses and the parts it protects. -/
structure AmpGroup where
  /-- Factor applied to `Ω`. -/
  k : Rat
  /-- Lower limit of `Ω` (none: no limit). -/
  omegaMin : Option Rat
  /-- Upper limit of the amplification (none: no limit). -/
  cap : Option Rat
  /-- The fuses of the group. -/
  fuses : List AmpFuse
  /-- The parts it protects. -/
  parts : List AmpPart
  deriving Repr

namespace AmpGroup

variable (G : AmpGroup)

/-- `Ω` used: `max(Ω, omegaMin)`; `none` if no fuse has `F > 0`. -/
def omegaUsed : Option Rat :=
  (omegaOf G.fuses).map fun w => match G.omegaMin with | some m => max w m | none => w

/-- The amplification of part `P` for `Ω` used `w`: `min(factor · w, cap)`. -/
def amp (w : Rat) (P : AmpPart) : Rat :=
  let a := P.factor.getD G.k * w
  match G.cap with | some c => min a c | none => a

/-- The amplified demand on part `P`: `base + amp · load`. -/
def demand (w : Rat) (P : AmpPart) : Rat := P.base + G.amp w P * P.load

/-- **The check of an amplified group**: some fuse has `F > 0`, and every part holds its
amplified demand. -/
def okB : Bool :=
  match G.omegaUsed with
  | none => false
  | some w => G.parts.all fun P => aboveB P.lo (G.demand w P) && decide (G.demand w P ≤ P.hi)

end AmpGroup

end Hierarchy

end Englib

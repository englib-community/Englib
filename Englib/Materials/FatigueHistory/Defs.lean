/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Defs
public import Englib.Core.Parallel.Defs
public import Englib.Materials.Rainflow.Defs

/-!
# Fatigue damage of a load history: definitions

The definitions of `Englib.Materials.FatigueHistory` that the checker runs (see there for what they
mean), without Mathlib.

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace FatigueHistory

/-- What a curve says about a cycle below its least stress. -/
inductive Below where
  /-- The damage of the least stress (safe for every curve that rises with the stress). -/
  | asLeast
  /-- No damage: the least stress of the curve is an endurance limit. -/
  | none
  deriving DecidableEq

/-- A curve of cycles to failure against stress (S–N curve), with its range:

* `basquin C m lo hi`: life `C / S ^ m` from the stress `lo` to `hi`;
* `points l`: tests or design values `(stress, life)`, with rising stress, joined by straight lines
  in logarithmic scales of both. -/
inductive Curve where
  /-- A power law. -/
  | basquin (C : Rat) (m : Nat) (lo hi : Rat)
  /-- Points. -/
  | points (l : List (Rat × Rat))

/-- Points with rising stress and falling life, all above 0, each line at least as steep as slope
1. -/
def pointsOk : List (Rat × Rat) → Bool
  | [] => true
  | [p] => decide (0 < p.1) && decide (0 < p.2)
  | p :: q :: t => decide (0 < p.1) && decide (0 < q.2) && decide (p.1 < q.1) &&
      decide (q.1 * q.2 ≤ p.1 * p.2) && pointsOk (q :: t)

namespace Curve

/-- The least stress of the curve. -/
def lo : Curve → Rat
  | basquin _ _ lo _ => lo
  | points l => (l.headD (0, 0)).1

/-- The greatest stress of the curve. -/
def hi : Curve → Rat
  | basquin _ _ _ hi => hi
  | points l => (l.getLastD (0, 0)).1

/-- Whether the numbers of a curve have a meaning: a life above 0 at every stress of a range above 0
that is not empty, falling as the stress rises. -/
def Valid : Curve → Prop
  | basquin C m lo hi => 0 < C ∧ 1 ≤ m ∧ 0 < lo ∧ lo ≤ hi
  | points l => 2 ≤ l.length ∧ pointsOk l = true

instance (c : Curve) : Decidable c.Valid := by
  cases c <;> unfold Valid <;> infer_instance

/-- The number of parts in which the line between two points is cut. More parts bring the damage of
the checker closer to the curve; any number is safe. A choice of this library. -/
def cuts : Nat := 16

/-- The damage of one cycle of stress `S` (input 0) on the line from `p` to `q`, straight in
logarithmic scales: `(S / s₁) ^ k / n₁` with `k = log (n₁ / n₂) / log (s₂ / s₁)`. -/
def lineFormula (p q : Rat × Rat) : Formula :=
  .div (.exp (.mul (.div (.log (.const (p.2 / q.2))) (.log (.const (q.1 / p.1))))
    (.log (.div (.var 0) (.const p.1))))) (.const p.2)

/-- The damage of one cycle of stress `s` on the line from `p` to `q`, or a little more. -/
def lineHi (p q : Rat × Rat) (s : Rat) : Rat :=
  if s = p.1 then 1 / p.2
  else if s = q.1 then 1 / q.2
  else match Formula.encloseQ #[⟨s, s⟩] (lineFormula p q) with
    | some J => J.hi
    | none => 1 / q.2

/-- The stresses that cut the line from `p` to `q`, with the damage at each. -/
def segment (p q : Rat × Rat) : List (Rat × Rat) :=
  (List.range (cuts + 1)).map fun (i : Nat) =>
    let s := p.1 + i * ((q.1 - p.1) / cuts)
    (s, lineHi p q s)

/-- The lines of a curve given by points: the greatest stress of each, with its cuts. -/
def linesOf : List (Rat × Rat) → List (Rat × List (Rat × Rat))
  | p :: q :: t => (q.1, segment p q) :: linesOf (q :: t)
  | _ => []

/-- The lines of the curve (none for a power law). -/
def lines : Curve → List (Rat × List (Rat × Rat))
  | basquin _ _ _ _ => []
  | points l => linesOf l

/-- Read a table of points at `S`, by straight lines. -/
def along : List (Rat × Rat) → Rat → Rat
  | [], _ => 0
  | [x], _ => x.2
  | x :: y :: t, S =>
    if S ≤ y.1 then x.2 + (S - x.1) * ((y.2 - x.2) / (y.1 - x.1)) else along (y :: t) S

/-- Read the lines at `S`. -/
def read : List (Rat × List (Rat × Rat)) → Rat → Rat
  | [], _ => 0
  | (e, seg) :: t, S => if S ≤ e then along seg S else read t S

/-- **The damage of one cycle**, or a little more: one over the life at the stress `S`, for `S` up
to the greatest stress of the curve. `T` is `lines` of the curve, computed once. -/
def perCycle (c : Curve) (T : List (Rat × List (Rat × Rat))) (b : Below) (S : Rat) : Rat :=
  if S < c.lo ∧ b = .none then 0 else
  let S := if S < c.lo then c.lo else S
  match c with
  | basquin C m _ _ => S ^ m / C
  | points _ => read T S

end Curve

/-- The correction for the mean stress of a cycle, a named law:

* `none`: no correction;
* `goodman s`: with a mean stress `M > 0`, the amplitude is divided by `1 − M / s` (the Goodman
  line, `s` the tensile strength); a mean stress below 0 gives no benefit. -/
inductive Mean where
  /-- No correction. -/
  | none
  /-- The Goodman line. -/
  | goodman (strength : Rat)

/-- Whether the numbers of the correction have a meaning. -/
def Mean.Valid : Mean → Prop
  | .none => True
  | .goodman s => 0 < s

instance (m : Mean) : Decidable m.Valid := by
  cases m <;> unfold Mean.Valid <;> infer_instance

/-- A load history and what it is compared with. -/
structure Data where
  /-- The loads, in order. -/
  loads : List Rat
  /-- Whether the history repeats, end to start. -/
  repeating : Bool
  /-- How many times it repeats. -/
  repeats : Nat
  /-- The least stress for one unit of load. -/
  scaleLo : Rat
  /-- The greatest stress for one unit of load. -/
  scaleHi : Rat
  /-- The curve. -/
  curve : Curve
  /-- Whether the curve is for stress ranges (`true`) or amplitudes. -/
  isRange : Bool
  /-- Cycles below the curve. -/
  below : Below
  /-- The correction for the mean stress. -/
  mean : Mean
  /-- The largest damage allowed. -/
  limit : Rat

namespace Data

/-- Whether the data have a meaning. -/
def Valid (d : Data) : Prop :=
  d.loads ≠ [] ∧ 0 < d.repeats ∧ (d.repeating = false → d.repeats = 1) ∧ 0 < d.scaleLo ∧
    d.scaleLo ≤ d.scaleHi ∧ d.curve.Valid ∧ d.mean.Valid ∧ 0 < d.limit

instance (d : Data) : Decidable d.Valid := by unfold Valid; infer_instance

/-- The common denominator of the loads. -/
def den (d : Data) : Nat := d.loads.foldl (fun a q => if q.den ∣ a then a else a.lcm q.den) 1

/-- The loads times their common denominator. -/
def ints (d : Data) : List Int :=
  let D := d.den
  d.loads.map fun q => q.num * ((D / q.den : Nat) : Int)

end Data

/-- The stress of a cycle is rounded up to this many parts of the greatest stress of the curve, so
that the numbers stay short. A choice of this library. -/
def grid : Nat := 1000000000

/-- The damage of a cycle is rounded up to this many parts of the damage allowed for one history. A
choice of this library. -/
def fineness : Nat := 1000000000000000

/-- The quotient rounded up, for `b > 0`. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

/-- The integers for the corrected stress of a cycle between the loads `x` and `y` (integers), as
parts of the greatest stress of the curve: `ceilDiv (k |x − y|) (q − s (x + y))`, the second part of
the divisor only for a mean above 0. -/
structure Coeffs where
  /-- The factor of the load range. -/
  k : Int
  /-- The divisor without mean stress. -/
  q : Int
  /-- The part of the divisor for the mean stress. -/
  s : Int

/-- `Coeffs` of the data, at the greatest stress for one unit of load. -/
def Data.coeffs (d : Data) : Coeffs :=
  let r : Rat := (if d.isRange then 1 else 1 / 2) * d.scaleHi / d.den * grid / d.curve.hi
  match d.mean with
  | .none => ⟨r.num, r.den, 0⟩
  | .goodman u =>
    let m : Rat := d.scaleHi / (2 * d.den * u)
    ⟨r.num * m.den, r.den * m.den, r.den * m.num⟩

/-- The corrected stress of a cycle, in parts of the greatest stress of the curve, rounded up;
`none` if it is above that stress, or if the mean stress reaches the strength. -/
def level (c : Coeffs) (x y : Int) : Option Nat :=
  let q := if 0 < x + y then c.q - c.s * (x + y) else c.q
  if 0 < q then
    let j := ceilDiv (c.k * Rainflow.gap x y) q
    if j ≤ grid then some j.toNat else none
  else none

/-- The damage of a cycle in units, rounded up; `none` outside the curve. `f` is the damage of a
stress, in units. -/
def cost (f : Nat → Nat) (c : Coeffs) (x : Int × Int) : Option Nat :=
  (level c x.1 x.2).map f

/-- The sum of the costs, `none` if one is missing. -/
def total (f : Nat → Nat) (c : Coeffs) (l : List (Int × Int)) : Option Nat :=
  (Par.map Par.chunkSize (cost f c) l).foldl (fun a b => match a, b with
    | some a, some b => some (a + b)
    | _, _ => none) (some 0)

namespace Data

/-- The unit of damage of the sum. -/
def unit (d : Data) : Rat := d.limit / ((d.repeats * fineness : Nat) : Rat)

/-- The damage of a level of stress, in units, rounded up. `T` is `Curve.lines` of the curve. -/
def units (d : Data) (T : List (Rat × List (Rat × Rat))) (j : Nat) : Nat :=
  (d.curve.perCycle T d.below (((j : Nat) : Rat) * d.curve.hi / grid) / d.unit).ceil.toNat

/-- `twice` with the lines `T` of the curve, computed once. -/
def twiceWith (d : Data) (T : List (Rat × List (Rat × Rat))) : Option Nat :=
  let r := Rainflow.cycles d.repeating d.ints
  let c := d.coeffs
  match total (d.units T) c r.1, total (d.units T) c r.2 with
  | some a, some b => some (2 * a + b)
  | _, _ => none

/-- **Twice the damage of one history, in units**, or a little more: two for each full cycle, one
for each half cycle. `none` if a cycle is outside the curve. -/
def twice (d : Data) : Option Nat := d.twiceWith d.curve.lines

/-- **The test**: valid data, every cycle inside the curve, and the damage of all repeats within
the limit. -/
def Check (d : Data) : Prop := d.Valid ∧ ∃ n ∈ d.twice, n ≤ 2 * fineness

instance (d : Data) : Decidable d.Check :=
  if hv : d.Valid then
    match h : d.twice with
    | none => isFalse fun ⟨_, n, hn, _⟩ => by simp [h] at hn
    | some n =>
      if hn : n ≤ 2 * fineness then isTrue ⟨hv, n, by simp [h], hn⟩
      else isFalse fun ⟨_, k, hk, hle⟩ => by
        simp only [h, Option.mem_def, Option.some.injEq] at hk
        exact hn (hk ▸ hle)
  else isFalse fun h => hv h.1

end Data

end FatigueHistory

end Englib

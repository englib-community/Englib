/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs
public import Std.Data.HashMap.Basic

/-!
# Bodies carried by joints, and their clearance over a motion: definitions

The definitions of `Englib.Control.Robotics.Motion` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section
universe u

namespace Englib

namespace Robot

/-- Three coordinates. -/
structure V3 (α : Type u) where
  /-- First coordinate. -/
  x : α
  /-- Second coordinate. -/
  y : α
  /-- Third coordinate. -/
  z : α
  deriving BEq, DecidableEq, Repr, Inhabited

/-- An axis of the current frame. -/
inductive Axis
  /-- First axis. -/
  | x
  /-- Second axis. -/
  | y
  /-- Third axis. -/
  | z
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One change of frame, from the base towards the body. Angles are in radians. -/
inductive Move
  /-- A fixed shift. -/
  | shift (v : V3 Rat)
  /-- A fixed turn about an axis. -/
  | turn (a : Axis) (angle : Rat)
  /-- A joint that turns about an axis, by the value of joint `j`. -/
  | hinge (a : Axis) (j : Nat)
  /-- A joint that slides along an axis, by the value of joint `j`. -/
  | slide (a : Axis) (j : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The joint that a change of frame depends on. -/
def Move.joint : Move → Option Nat
  | .hinge _ j => some j
  | .slide _ j => some j
  | _ => none

/-- A body: every point within `radius` of the convex hull of `points`, which are given in the
frame reached by `moves`. Two points make a capsule, eight a box with round edges. -/
structure Body where
  /-- Name, for the messages. -/
  name : String
  /-- The changes of frame from the base to the body. -/
  moves : List Move
  /-- The corners. -/
  points : List (V3 Rat)
  /-- The radius around their hull. -/
  radius : Rat
  deriving Inhabited

/-- Whether the body depends on a joint. -/
def Body.moving (b : Body) : Bool := b.moves.any fun m => m.joint.isSome

/-! ### Polynomials of the time -/

/-- `carry + (m + h τ) l(τ)`, as a polynomial in `τ`. -/
def mulLin (m h : Rat) : Rat → List Rat → List Rat
  | carry, [] => [carry]
  | carry, a :: l => (carry + m * a) :: mulLin m h (h * a) l

/-- The polynomial `p(m + h τ)` in `τ` (coefficients by rising powers). -/
def recentre (m h : Rat) : List Rat → List Rat
  | [] => []
  | c :: l => mulLin m h c (recentre m h l)

/-- The sum of the sizes. -/
def sizeSum (l : List Rat) : Rat := l.foldr (fun a s => a.abs + s) 0

/-- A middle value and a half width that hold `p(t)` for every `t` within `h` of `m`. -/
def around (m h : Rat) (p : List Rat) : Rat × Rat :=
  match recentre m h p with
  | [] => (0, 0)
  | c :: l => (c, sizeSum l)

/-! ### Points on a grid, with an error -/

/-- Lengths are whole numbers of `1 / grid`. -/
def grid : Nat := 2 ^ 18

/-- Sines and cosines are whole numbers of `1 / 2 ^ trigBits`. -/
def trigBits : Nat := 30

/-- What a joint or a fixed turn does, for every value it can take: `c` and `s` near the cosine and
sine (in `1 / 2 ^ trigBits`), `d` how far `(cos, sin)` can be from them, and for a slide `mid` and
`off` (in `1 / grid`). -/
structure Reading where
  /-- Cosine. -/
  c : Int
  /-- Sine. -/
  s : Int
  /-- Error of the pair. -/
  d : Int
  /-- Middle of a slide. -/
  mid : Int
  /-- Error of the slide. -/
  off : Int
  deriving Repr, Inhabited

/-- The reading of an angle (or a length) within `w` of `m`. -/
def read (m w : Rat) : Reading :=
  let t := TrigBounds.sinCosQ m
  let T : Rat := ((2 ^ trigBits : Nat) : Rat)
  let G : Rat := (grid : Rat)
  { c := (t.2.1 * T).floor, s := (t.1.1 * T).floor
    d := ((w + t.1.2 + t.2.2) * T).ceil + 2
    mid := (m * G).floor, off := (w * G).ceil + 1 }

/-- A number at least the square root of `n`. -/
def rootUp (n : Int) : Int := (Nat.sqrt n.toNat : Int) + 1

/-- A whole number of `1 / 2 ^ trigBits` cut to a whole number. -/
def cut (a : Int) : Int := a >>> trigBits

/-- A point of the grid, and how far the true point can be from it. -/
structure Spot where
  /-- The point. -/
  p : V3 Int
  /-- The error. -/
  e : Int
  deriving Repr, Inhabited

/-- The error that a turn adds to a point with coordinates `u`, `v` across the axis. -/
def turnCost (r : Reading) (u v : Int) : Int := cut (r.d * rootUp (u * u + v * v)) + 3

/-- A turn about an axis. -/
def Spot.turn (a : Axis) (r : Reading) (q : Spot) : Spot :=
  let p := q.p
  match a with
  | .x => ⟨⟨p.x, cut (r.c * p.y - r.s * p.z), cut (r.s * p.y + r.c * p.z)⟩,
      q.e + turnCost r p.y p.z⟩
  | .y => ⟨⟨cut (r.c * p.x + r.s * p.z), p.y, cut (r.c * p.z - r.s * p.x)⟩,
      q.e + turnCost r p.z p.x⟩
  | .z => ⟨⟨cut (r.c * p.x - r.s * p.y), cut (r.s * p.x + r.c * p.y), p.z⟩,
      q.e + turnCost r p.x p.y⟩

/-- A slide along an axis. -/
def Spot.slide (a : Axis) (r : Reading) (q : Spot) : Spot :=
  match a with
  | .x => ⟨{ q.p with x := q.p.x + r.mid }, q.e + r.off⟩
  | .y => ⟨{ q.p with y := q.p.y + r.mid }, q.e + r.off⟩
  | .z => ⟨{ q.p with z := q.p.z + r.mid }, q.e + r.off⟩

/-- The nearest grid point below, coordinate by coordinate. -/
def onGrid (v : V3 Rat) : V3 Int :=
  ⟨(v.x * grid).floor, (v.y * grid).floor, (v.z * grid).floor⟩

/-- One change of frame, prepared once: fixed shifts and turns are read only once. -/
inductive Step
  /-- A shift by grid units. -/
  | shift (v : V3 Int)
  /-- A fixed turn. -/
  | turn (a : Axis) (r : Reading)
  /-- A turning joint. -/
  | hinge (a : Axis) (j : Nat)
  /-- A sliding joint. -/
  | slide (a : Axis) (j : Nat)
  deriving Inhabited

/-- Prepares a change of frame. -/
def Move.prepare : Move → Step
  | .shift v => .shift (onGrid v)
  | .turn a t => .turn a (read t 0)
  | .hinge a j => .hinge a j
  | .slide a j => .slide a j

/-- Applies a prepared change of frame, `q j` being the reading of joint `j`. -/
def Step.apply (q : Nat → Reading) (m : Step) (s : Spot) : Spot :=
  match m with
  | .shift v => ⟨⟨s.p.x + v.x, s.p.y + v.y, s.p.z + v.z⟩, s.e + 2⟩
  | .turn a r => s.turn a r
  | .hinge a j => s.turn a (q j)
  | .slide a j => s.slide a (q j)

/-- A body prepared once. -/
structure Ready where
  /-- The changes of frame. -/
  steps : List Step
  /-- The corners on the grid. -/
  points : List (V3 Int)
  deriving Inhabited

/-- Prepares a body. -/
def Body.prepare (b : Body) : Ready := ⟨b.moves.map Move.prepare, b.points.map onGrid⟩

/-- The corners of a body, placed. -/
def Ready.place (q : Nat → Reading) (b : Ready) : List Spot :=
  b.points.map fun p => b.steps.foldr (fun m s => m.apply q s) ⟨p, 2⟩

/-! ### A plane between two bodies -/

/-- Scalar product. -/
def dot (n p : V3 Int) : Int := n.x * p.x + n.y * p.y + n.z * p.z

/-- Whether the plane across `n` keeps every pair of corners apart by `gap` (grid units), and the
errors of the corners. -/
def splits (n : V3 Int) (gap : Int) (A B : List Spot) : Bool :=
  let N := rootUp (dot n n)
  -- each side by itself: as many steps as corners, not as pairs of corners
  match A.map (fun a => dot n a.p - N * a.e), B.map fun b => dot n b.p + N * b.e with
  | a :: as, b :: bs => decide (N * gap ≤ as.foldl min a - bs.foldl max b)
  | _, _ => false

/-- Size of the numbers of a guessed direction, in bits. With `grid`, the products of `splits` stay
below 31 bits for a robot of some metres, which Lean computes fastest. -/
def dirBits : Nat := 10

/-- The direction from the middle of `B`'s corners to the middle of `A`'s, cut to small numbers. -/
def between (A B : List Spot) : V3 Int :=
  let sum := fun (l : List Spot) (f : V3 Int → Int) => l.foldl (fun s q => s + f q.p) 0
  let d := fun f => (B.length : Int) * sum A f - (A.length : Int) * sum B f
  let v : V3 Int := ⟨d (·.x), d (·.y), d (·.z)⟩
  let k := (max v.x.natAbs (max v.y.natAbs v.z.natAbs)).log2 - dirBits
  ⟨v.x >>> k, v.y >>> k, v.z >>> k⟩

/-- The directions that the checker tries when the certificate gives none. They are long, because
`rootUp` rounds their length up to a whole number. -/
def guesses (A B : List Spot) : List (V3 Int) :=
  let u : Int := 2 ^ dirBits
  [between A B, ⟨u, 0, 0⟩, ⟨-u, 0, 0⟩, ⟨0, u, 0⟩, ⟨0, -u, 0⟩, ⟨0, 0, u⟩, ⟨0, 0, -u⟩]

/-- Whether some plane keeps the bodies apart: those of the certificate (`planes`) first. -/
def apart (planes : List (V3 Int)) (gap : Int) (A B : List Spot) : Bool :=
  (planes.any fun n => splits n gap A B) || (guesses A B).any fun n => splits n gap A B

/-! ### The motion -/

/-- One pair of bodies to keep apart. -/
structure Pair where
  /-- First body. -/
  a : Nat
  /-- Second body. -/
  b : Nat
  /-- The gap between the hulls: both radii and the clearance, in grid units, rounded up. -/
  gap : Int
  deriving Inhabited

/-- A part of a piece of the motion: the times within `h` of `m`, and the planes of the certificate
for some pairs. -/
structure Part where
  /-- The polynomial of each joint. -/
  joints : List (List Rat)
  /-- The middle. -/
  m : Rat
  /-- Half the length. -/
  h : Rat
  /-- Planes, each with the number of its pair. -/
  planes : List (Nat × V3 Int)
  deriving Inhabited

/-- The reading of every joint over a part. -/
def Part.readings (t : Part) : Array Reading :=
  (t.joints.map fun p => let r := around t.m t.h p; read r.1 r.2).toArray

/-- The reading of every joint over a part, when joint `j` can be as far as `errors[j]` from its
polynomial. -/
def Part.readingsNear (errors : List Rat) (t : Part) : Array Reading :=
  (t.joints.zipIdx.map fun e =>
    let r := around t.m t.h e.1
    read r.1 (r.2 + errors.getD e.2 0)).toArray

/-- Whether every joint stays within its limits over a part. -/
def Part.within (limits : List (Rat × Rat)) (t : Part) : Bool :=
  (t.joints.zip limits).all fun e =>
    let r := around t.m t.h e.1
    decide (e.2.1 ≤ r.1 - r.2) && decide (r.1 + r.2 ≤ e.2.2)

/-- The reading of a joint that the motion does not name: it stays at 0. -/
def still : Reading := read 0 0

/-- Whether every pair is apart over a part, when joint `j` can be as far as `errors[j]` from its
polynomial. -/
def Part.clear (bodies : List Ready) (pairs : List Pair) (errors : List Rat) (t : Part) : Bool :=
  let q := t.readingsNear errors
  let at_ := fun j => q.getD j still
  let placed := (bodies.map fun b => b.place at_).toArray
  let planes : Std.HashMap Nat (List (V3 Int)) :=
    t.planes.foldl (fun h p => h.insert p.1 (p.2 :: h.getD p.1 [])) ∅
  pairs.zipIdx.all fun e =>
    apart (planes.getD e.2 []) e.1.gap (placed.getD e.1.a []) (placed.getD e.1.b [])

/-- How a piece is halved: the depth of each part in order, with its planes. -/
abbrev Cuts := List (Nat × List (Nat × V3 Int))

/-- The parts of the times within `h` of `m`, halving until the depth of the next part is reached;
`none` if the depths do not fit. `fuel` bounds the depth. -/
def parts (joints : List (List Rat)) :
    Nat → Nat → Rat → Rat → Cuts → Option (List Part × Cuts)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | fuel + 1, depth, m, h, (d, planes) :: rest =>
    if d = depth then some ([⟨joints, m, h, planes⟩], rest) else
      match parts joints fuel (depth + 1) (m - h / 2) (h / 2) ((d, planes) :: rest) with
      | none => none
      | some (l, rest) =>
        match parts joints fuel (depth + 1) (m + h / 2) (h / 2) rest with
        | none => none
        | some (r, rest) => some (l ++ r, rest)

/-- The most often that a piece may be halved. -/
def maxDepth : Nat := 40

/-- The parts of a whole piece, the times from 0 to 1. -/
def pieceParts (joints : List (List Rat)) (cuts : Cuts) : Option (List Part) :=
  match parts joints (maxDepth + 1) 0 (1 / 2) (1 / 2) cuts with
  | some (l, []) => some l
  | _ => none

end Robot

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Linkage.Path.Defs
public import Englib.Mechanical.Linkage.Search
public import Englib.Core.Elementary.CosPi.Defs
public import Englib.Cert.Basic

/-!
# Certificates: a planar linkage over a whole turn of its crank

```json
{ "kind": "linkage",
  "points": [ {"name": "A", "fixed": [0, 0]}, {"name": "D", "fixed": [4, 0]},
              {"name": "B", "around": "A", "at": [1, 0]},
              {"name": "C", "start": [3, 3]} ],
  "links": [ {"from": "B", "to": "C", "length": 4}, {"from": "C", "to": "D", "length": 3} ],
  "turn": {"from": 0, "to": 360}, "startWithin": 0.5,
  "limits": [ {"name": "transmission angle", "type": "angle", "points": ["B", "C", "D"],
               "min": 40, "max": 140} ] }
```

A point is fixed, or turns with the crank `around` a fixed point (`at` is its place, seen from that
point, when the crank is at 0°), or is a moving joint near `start` at the first angle, or lies `on`
a body carried by two other points. Links keep a distance; `guides` keep a point on a line. There
must be two such conditions for each moving joint.

The certificate holds the question only: the checker follows the motion itself
(`Englib.Mechanical.Linkage.Search`), and checks every piece of it with exact fractions.

## Main definitions

* `Cert.LinkageLit`, `Cert.VerifiedLinkage`, `Cert.verifyLinkageJson`.

## Main statements

* `Cert.VerifiedLinkage.moves` (in `Meaning`): **one continuous motion of the joints over the whole
  range**, with closed loops, no singular position and every limit kept.
* `Cert.VerifiedLinkage.repeats` (in `Meaning`): over a full turn, the motion comes back to its
  start and repeats for ever.

## Tags

certificate, JSON, mechanism, linkage, four-bar, slider-crank, transmission angle, coupler curve
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One point of the mechanism: exactly one of `fixed`, `around` (with `at`), `start`, `on` (with
`at`). -/
structure LinkagePointLit where
  /-- Its name. -/
  name : String
  /-- Coordinates of a point that does not move. -/
  fixed : Option (Array RatLit) := none
  /-- The fixed point around which it turns with the crank. -/
  around : Option String := none
  /-- First approximate position of a moving joint. -/
  start : Option (Array RatLit) := none
  /-- The two points that carry the body to which it belongs. -/
  on : Option (Array String) := none
  /-- For a fixed point: each of its two coordinates may differ by this. For a point of the crank:
  its distance from the centre may. -/
  tolerance : Option RatLit := none
  /-- With `around`: its place seen from the centre when the crank is at 0°. With `on: [P, Q]`:
  `[a, b]` for the point `P + a (Q − P) + b (Q − P turned by 90°)`. -/
  «at» : Option (Array RatLit) := none
  deriving FromJson

/-- A link of fixed length between two points. -/
structure LinkageRodLit where
  /-- First end. -/
  «from» : String
  /-- Second end. -/
  to : String
  /-- Length. -/
  length : RatLit
  /-- The length may differ by this. -/
  tolerance : Option RatLit := none
  deriving FromJson

/-- A line on which a point slides. -/
structure LinkageGuideLit where
  /-- The point. -/
  point : String
  /-- A point of the line. -/
  through : Array RatLit
  /-- The direction of the line. -/
  direction : Array RatLit
  /-- Each coordinate of `through` may differ by this. -/
  tolerance : Option RatLit := none
  deriving FromJson

/-- The angles of the crank, in degrees. -/
structure LinkageTurnLit where
  /-- First angle, from 0 to 360. -/
  «from» : RatLit
  /-- Last angle; a full turn when it is `from + 360`. -/
  to : RatLit
  deriving FromJson

/-- A limit along the whole motion. -/
structure LinkageLimitLit where
  /-- Its name. -/
  name : String
  /-- `"distance"`, `"position"` or `"angle"`. -/
  type : String
  /-- The points: two for a distance, one for a position, three for an angle (the second is its
  vertex). -/
  points : Array String
  /-- For a position: the direction along which it is measured. -/
  direction : Option (Array RatLit) := none
  /-- Lowest value allowed (degrees for an angle). -/
  min : Option RatLit := none
  /-- Highest value allowed (degrees for an angle). -/
  max : Option RatLit := none
  /-- With `max` alone: the greatest value is at least this. With `min` alone: the least value is at
  most this. -/
  reaches : Option RatLit := none
  /-- With `reaches`: the angles of the crank between which the extreme value is taken. -/
  between : Option (Array RatLit) := none
  deriving FromJson

/-- A path wanted for a point. -/
structure LinkagePathLit where
  /-- Its name. -/
  name : String
  /-- The point. -/
  point : String
  /-- The largest distance allowed. -/
  within : RatLit
  /-- The corners: `[x, y]`, or `[angle, x, y]` with the angle of the crank there. -/
  corners : Array (Array RatLit)
  /-- For corners without angles: the angles of the crank between which the path is asked. -/
  between : Option (Array RatLit) := none
  deriving FromJson

/-- Raw (untrusted) certificate. -/
structure LinkageLit where
  /-- Must be `"linkage"`. -/
  kind : String
  /-- The points, each after the points that it names. -/
  points : Array LinkagePointLit
  /-- The links. -/
  links : Array LinkageRodLit
  /-- The guides. -/
  guides : Option (Array LinkageGuideLit) := none
  /-- The angles of the crank. -/
  turn : LinkageTurnLit
  /-- At the first angle, each coordinate of each joint lies within this of `start`. -/
  startWithin : RatLit
  /-- The limits. -/
  limits : Option (Array LinkageLimitLit) := none
  /-- The wanted paths. -/
  paths : Option (Array LinkagePathLit) := none
  deriving FromJson

open Linkage

/-- A point of the mechanism. -/
structure MechPoint (n : Nat) where
  /-- Abscissa. -/
  x : Form n
  /-- Ordinate. -/
  y : Form n

/-- `P − Q`. -/
def MechPoint.sub {n : Nat} (P Q : MechPoint n) : MechPoint n :=
  ⟨P.x.addMul (-1) Q.x, P.y.addMul (-1) Q.y⟩

/-- The square of the distance of two points. -/
def distMeasure {n : Nat} (P Q : MechPoint n) : Measure n :=
  let d := P.sub Q
  .dot d.x d.y d.x d.y

/-- A limit asked by the certificate. -/
inductive LinkageLimit (n : Nat) where
  /-- The distance of two points. -/
  | distance (P Q : MechPoint n) (lo hi : Option Rat)
  /-- The position `ux · x + uy · y` of a point. -/
  | position (P : MechPoint n) (ux uy : Rat) (lo hi : Option Rat)
  /-- The angle at `V` between the directions to `P` and to `Q`, in degrees; the distances `V P` and
  `V Q` never change, and lie in the ranges `a` and `b`. -/
  | angle (P V Q : MechPoint n) (a b : Rat × Rat) (lo hi : Option Rat)

/-- At most `x y c` for all `x`, `y` in the ranges `a`, `b` of positive numbers. -/
def leastProduct (a b : Rat × Rat) (c : Rat) : Rat :=
  (if 0 ≤ c then a.1 * b.1 else a.2 * b.2) * c

/-- At least `x y c` for all `x`, `y` in the ranges `a`, `b` of positive numbers. -/
def greatestProduct (a b : Rat × Rat) (c : Rat) : Rat :=
  (if 0 ≤ c then a.2 * b.2 else a.1 * b.1) * c

/-- The limit on a quantity of the mechanism. An angle is bounded through its cosine. -/
def LinkageLimit.limit {n : Nat} : LinkageLimit n → Limit n
  | .distance P Q lo hi => ⟨distMeasure P Q, lo.map (· ^ 2), hi.map (· ^ 2)⟩
  | .position P ux uy lo hi =>
    ⟨.lin ((⟨0, 0, 0, fun _ => 0⟩ : Form n).addMul ux P.x |>.addMul uy P.y), lo, hi⟩
  | .angle P V Q a b lo hi =>
    let p := P.sub V
    let q := Q.sub V
    ⟨.dot p.x p.y q.x q.y, hi.map fun d => greatestProduct a b (TrigBounds.cosPiHiQ (d / 180)),
      lo.map fun d => leastProduct a b (TrigBounds.cosPiLoQ (d / 180))⟩

/-- Two coordinates are the same. -/
def sameForm {n : Nat} (f g : Form n) : Bool :=
  decide (f.a = g.a ∧ f.b = g.b ∧ f.d = g.d) &&
    (List.finRange n).all fun i => decide (f.e i = g.e i)

/-- The quantity is the square of the length of the vector `(x, y)`. -/
def isSquareOf {n : Nat} (m : Measure n) (x y : Form n) : Bool :=
  match m with
  | .dot X₁ Y₁ X₂ Y₂ => sameForm X₁ x && sameForm Y₁ y && sameForm X₂ x && sameForm Y₂ y
  | .lin _ => false

/-- Two vectors are the same. -/
def samePoint {n : Nat} (P Q : MechPoint n) : Bool := sameForm P.x Q.x && sameForm P.y Q.y

/-- A coordinate that never changes. -/
def isConst {n : Nat} (f : Form n) : Bool :=
  decide (f.b = 0 ∧ f.d = 0) && (List.finRange n).all fun i => decide (f.e i = 0)

/-- The distance of `P` and `Q` never changes and lies in the range `L`: they are the ends of a link
whose length, tolerance included, is in it, or two points that do not move. `links` lists the ends
of each link and its number among the equations. -/
def lengthOk {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (P Q : MechPoint n) (L : Rat × Rat) : Bool :=
  let d := P.sub Q
  let s := d.x.a * d.x.a + d.y.a * d.y.a
  (isConst d.x && isConst d.y && decide (L.1 ^ 2 ≤ s ∧ s ≤ L.2 ^ 2)) ||
    links.any fun (A, B, k) =>
      decide (L.1 ^ 2 ≤ S.v k - (S.tol k).abs ∧ S.v k + (S.tol k).abs ≤ L.2 ^ 2) &&
      (let e := A.sub B; isSquareOf (S.m k) e.x e.y) &&
      ((samePoint P A && samePoint Q B) || (samePoint P B && samePoint Q A))

/-- A bound that can be asked, between `least` and `most` if they are given. -/
def boundOk (least most x : Option Rat) : Bool :=
  match x with
  | none => true
  | some x => (match least with | none => true | some a => decide (a ≤ x)) &&
      match most with | none => true | some b => decide (x ≤ b)

/-- At least one bound, in order, each of them possible. -/
def boundsOk (least most lo hi : Option Rat) : Bool :=
  (lo.isSome || hi.isSome) && boundOk least most lo && boundOk least most hi && boundOk lo none hi

/-- A limit that can be asked: bounds in order; not negative for a distance; from 0° to 180° and
between known lengths for an angle. -/
def LinkageLimit.ok {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n)) :
    LinkageLimit n → Bool
  | .distance _ _ lo hi => boundsOk (some 0) none lo hi
  | .position _ ux uy lo hi => boundsOk none none lo hi && decide (ux ≠ 0 ∨ uy ≠ 0)
  | .angle P V Q a b lo hi => boundsOk (some 0) (some 180) lo hi &&
      decide ((0 < a.1 ∧ a.1 ≤ a.2) ∧ 0 < b.1 ∧ b.1 ≤ b.2) && lengthOk S links P V a &&
      lengthOk S links Q V b

/-- The same quantity with other bounds. -/
def LinkageLimit.withBounds {n : Nat} (lo hi : Option Rat) : LinkageLimit n → LinkageLimit n
  | .distance P Q _ _ => .distance P Q lo hi
  | .position P ux uy _ _ => .position P ux uy lo hi
  | .angle P V Q a b _ _ => .angle P V Q a b lo hi

/-- The greatest (or the least) value of a quantity is at least (at most) `value`, and is taken
between two angles of the crank. -/
structure LinkageReach (n : Nat) where
  /-- The quantity. -/
  l : LinkageLimit n
  /-- The greatest value; else the least. -/
  greatest : Bool
  /-- The bound that it reaches. -/
  value : Rat
  /-- First angle (degrees). -/
  a : Rat
  /-- Last angle. -/
  b : Rat

namespace LinkageReach

variable {n : Nat} (r : LinkageReach n)

/-- What holds somewhere between the two angles. -/
def up : LinkageLimit n := if r.greatest then r.l.withBounds (some r.value) none else
  r.l.withBounds none (some r.value)

/-- What holds everywhere else. -/
def down : LinkageLimit n := if r.greatest then r.l.withBounds none (some r.value) else
  r.l.withBounds (some r.value) none

/-- Both, on the quantity of the mechanism. -/
def reach : Reach n := ⟨r.up.limit, r.down.limit, r.a, r.b⟩

/-- The check, over the pieces of a full turn. -/
def ok (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (ps : List (Nat × Piece n)) : Bool :=
  r.up.ok S links && r.down.ok S links && decide (r.a ≤ r.b) && r.reach.reached S ps &&
    (r.reach.outside S ps).isNone

end LinkageReach

/-- `2 arctan t + 180° k` is at most `d` degrees. -/
def angleBefore (k : Nat) (t d : Rat) : Bool :=
  let v := (d - 180 * k) / 360
  (decide (t = 0) && decide (0 ≤ v)) || (decide (t = -1) && decide (-1 / 4 ≤ v)) ||
    decide (TrigBounds.atanHiQ t ≤ v * (if 0 ≤ v then TrigBounds.piLo else TrigBounds.piHi))

/-- `d` degrees is at most `2 arctan t + 180° k`. -/
def angleAfter (k : Nat) (t d : Rat) : Bool :=
  let v := (d - 180 * k) / 360
  (decide (t = 0) && decide (v ≤ 0)) || (decide (t = 1) && decide (v ≤ 1 / 4)) ||
    decide (v * (if 0 ≤ v then TrigBounds.piHi else TrigBounds.piLo) ≤ TrigBounds.atanLoQ t)

/-- The first piece starts at most this many degrees before the first angle. -/
def startSlack : Rat := 1

/-- The range of angles is covered: over a full turn, the last piece meets the first one again and
the motion comes back to its start; otherwise the last piece ends after the last angle. -/
def rangeOk {n : Nat} (S : System n) (k : Nat) (from_ to : Rat) (p : Piece n)
    (qs : List (Piece n)) : Bool :=
  decide (p.odd = decide (k % 2 = 1)) && angleBefore k (p.t₀ - p.h) from_ &&
    angleAfter k (p.t₀ - p.h) (from_ - startSlack) &&
    (if to = from_ + 360 then
      (lastOf p qs).joins S p &&
        decide (halves p qs + (if (lastOf p qs).odd = p.odd then 0 else 1) = 2)
    else angleAfter (k + halves p qs) ((lastOf p qs).t₀ + (lastOf p qs).h) to)

/-- At the first angle, the joints lie within `r` of `start`. -/
def startOk {n : Nat} (S : System n) (p : Piece n) (start : Fin n → Rat) (r : Rat) : Bool :=
  (List.finRange n).all fun i =>
    decide ((evalQ (-p.h) (p.x i) - start i).abs + p.tight S * p.w i ≤ r)

/-- How a size enters its equation. -/
inductive SizeKind where
  /-- The length of a link: the equation has its square. -/
  | length
  /-- A coordinate of a pivot, or the place of a guide. -/
  | place
  /-- How much farther from its centre than the nominal place `(u, v)` a pin of the crank is, in the
  same direction. It enters two equations, for the first (`false`) and the second (`true`)
  coordinate of the pin; `first` is the number of the first one, whose size counts for both. -/
  | pin (second : Bool) (first : Nat) (u v : Rat)

/-- A size of the mechanism that is known up to a tolerance, and that an equation fixes. -/
structure MechSize where
  /-- How it enters the equation. -/
  kind : SizeKind
  /-- The nominal size. -/
  nominal : Rat
  /-- The true size differs from it by at most this. -/
  tol : Rat

/-- The nominal value of the equation. The equations of a pin have the nominal pin on their left
side. -/
def MechSize.value (z : MechSize) : Rat :=
  match z.kind with
  | .length => z.nominal ^ 2
  | .place => z.nominal
  | .pin .. => 0

/-- How much the value of the equation may differ. -/
def MechSize.slack (z : MechSize) : Rat :=
  match z.kind with
  | .length => 2 * z.nominal.abs * z.tol + z.tol ^ 2
  | .place => z.tol
  | .pin .. => z.tol

/-- Each pin has a direction, and its two equations have the same nominal size, 0, and tolerance. -/
def pinsOk {n : Nat} (sizes : Fin n → MechSize) : Bool :=
  (List.finRange n).all fun k => match (sizes k).kind with
    | .pin _ o u v => decide (u ≠ 0 ∨ v ≠ 0) &&
      if h : o < n then decide ((sizes ⟨o, h⟩).nominal = 0 ∧ (sizes ⟨o, h⟩).tol = (sizes k).tol)
      else false
    | _ => true

/-- A verified certificate. -/
structure VerifiedLinkage where
  /-- Number of coordinates of the moving joints. -/
  n : Nat
  /-- The equations. -/
  S : System n
  /-- The size that each equation fixes, with its tolerance. -/
  sizes : Fin n → MechSize
  /-- The links: their ends, and their number among the equations. -/
  links : List (MechPoint n × MechPoint n × Fin n)
  /-- The limits. -/
  limits : List (LinkageLimit n)
  /-- First angle (degrees). -/
  from_ : Rat
  /-- Last angle (degrees). -/
  to : Rat
  /-- The half-turn of the first piece. -/
  k : Nat
  /-- The first piece. -/
  p : Piece n
  /-- The other pieces. -/
  qs : List (Piece n)
  /-- First position of the joints, as given. -/
  start : Fin n → Rat
  /-- How near the first position is. -/
  within : Rat
  /-- **Proof**: there are joints, and the angles are in order. -/
  hSome : 0 < n ∧ 0 ≤ from_ ∧ from_ < to ∧ to ≤ from_ + 360
  /-- **Proof**: the equations have the values of these sizes. -/
  hSizes : ∀ k, S.v k = (sizes k).value ∧ S.tol k = (sizes k).slack
  /-- **Proof**: the two equations of each pin belong together. -/
  hPins : pinsOk sizes = true
  /-- **Proof**: every piece passes, and each continues the one before. -/
  hChain : chainOk S (limits.map LinkageLimit.limit) p qs = true
  /-- **Proof**: the pieces cover the angles. -/
  hRange : rangeOk S k from_ to p qs = true
  /-- **Proof**: the motion starts at the given position. -/
  hStart : startOk S p start within = true
  /-- **Proof**: the limits can be asked. -/
  hLimits : ∀ l ∈ limits, l.ok S links = true
  /-- The wanted paths, each with a **proof** that the test passes on every piece. -/
  paths : List { w : Path n // w.ok = true ∧ w.leaves S (indexed k p qs) = none }
  /-- The extreme values, each with a **proof** that the test passes on a full turn. -/
  reaches : List { r : LinkageReach n // r.ok S links (indexed k p qs) = true }
  /-- **Proof**: paths and extreme values are asked for a full turn only. -/
  hTurn : (paths.isEmpty = true ∧ reaches.isEmpty = true) ∨ to = from_ + 360 ∧ from_ < 360
  /-- Names of the limits (for the report). -/
  names : List String
  /-- Lowest and highest value of each limit's quantity seen (for the report). -/
  seen : List (Float × Float)

/-- The angle of the crank in degrees at `t` in a half-turn, for messages. -/
def degreesF (odd : Bool) (t : Rat) : Float :=
  let a := 2 * Float.atan (TrigBounds.toFloat t) * 180 / piFloat + (if odd then 180 else 0)
  if a < 0 then a + 360 else a

/-- A number for a message, from floating point. -/
def showF (x : Float) : String := showShort (Approx.round 24 x)

/-- The value shown for a limit: a distance, a position, or an angle in degrees. -/
def LinkageLimit.shown {n : Nat} (l : LinkageLimit n) (v : Rat) : Float :=
  let x := TrigBounds.toFloat v
  match l with
  | .distance .. => x.sqrt
  | .position .. => x
  | .angle _ _ _ a b _ _ =>
    let y := x / TrigBounds.toFloat ((a.1 * b.1 + a.2 * b.2) / 2)
    Float.acos (max (-1) (min 1 y)) * 180 / piFloat

/-- The lowest and the highest value seen at the ends and in the middle of the pieces, each with the
angle of the crank. -/
def LinkageLimit.seen {n : Nat} (l : LinkageLimit n) (ps : List (Piece n)) :
    (Float × Float) × Float × Float :=
  let vs := ps.flatMap fun p => [-p.h, 0, p.h].map fun d =>
    (l.shown (evalQ d (p.meas l.limit.m)), degreesF p.odd (p.t₀ + d))
  let v := vs.headD (0, 0)
  vs.foldl (fun r x => (if x.1 < r.1.1 then x else r.1, if r.2.1 < x.1 then x else r.2)) (v, v)

/-- Find a point by its name. -/
def findPoint {n : Nat} (ps : List (String × MechPoint n)) (what name : String) :
    Except String (MechPoint n) :=
  match ps.lookup name with
  | some P => pure P
  | none => throw s!"{what}: there is no point \"{name}\" (a point must come before those that \
      name it)"

/-- Refuse a part of the certificate, with its name. -/
def refuse {α : Type} (what why : String) : Except String α := .error (what ++ ": " ++ why)

/-- Read each item of a list, with its number. (One compiled loop for all lists: a `for` loop is
compiled anew for each body.) -/
def readEach {α β : Type} (f : Nat → α → Except String β) : (i : Nat) → List α →
    Except String (List β)
  | _, [] => pure []
  | i, x :: xs => do
    let y ← f i x
    let ys ← readEach f (i + 1) xs
    pure (y :: ys)

/-- Read two numbers. -/
def readPair (what : String) (a : Array RatLit) : Except String (Rat × Rat) := do
  checkVector what a 2
  return (vecEntry a 0, vecEntry a 1)

/-- Read a tolerance: 0 when it is left out. -/
def readTolerance (what : String) (t : Option RatLit) : Except String Rat := do
  let some t := t | return 0
  checkVector s!"{what}: tolerance" #[t] 1
  unless decide (0 ≤ t.toRat) do refuse what "the tolerance must not be negative"
  return t.toRat

/-- The number of coordinates of the joints: a pivot or a pin of the crank with a tolerance counts
as a joint, whose place is fixed by equations of its own. -/
def LinkageLit.size (c : LinkageLit) : Nat :=
  2 * c.points.toList.countP fun p => p.start.isSome || p.tolerance.isSome

/-- What is read of the points: their names and places, the first positions of the joints, and the
equations of the pivots and pins that have a tolerance. -/
structure PointsRead (n : Nat) where
  /-- Names and places. -/
  out : List (String × MechPoint n) := []
  /-- First positions of the joints. -/
  start : Array Rat := #[]
  /-- Equations of the pivots and pins that have a tolerance. -/
  eqs : Array (Measure n × MechSize) := #[]

/-- Read a point, after those before it. `ps` are all points, and `angle` is the first angle in
radians. -/
def readPoint {n : Nat} (ps : Array LinkagePointLit) (angle : Float) (R : PointsRead n)
    (p : LinkagePointLit) : Except String (PointsRead n) := do
  let ⟨out, start, eqs⟩ := R
  let zero : Form n := ⟨0, 0, 0, fun _ => 0⟩
  let joint := fun (i : Nat) => (⟨{ zero with e := fun j => if j.val = i then 1 else 0 },
    { zero with e := fun j => if j.val = i + 1 then 1 else 0 }⟩ : MechPoint n)
  let what := s!"point {p.name}"
  let tol ← readTolerance what p.tolerance
  if (out.lookup p.name).isSome then throw s!"points: the name \"{p.name}\" is given twice"
  let done := fun (P : MechPoint n) => (⟨out ++ [(p.name, P)], start, eqs⟩ : PointsRead n)
  -- A joint whose first position is `(x, y)`, with the equations that fix it.
  let J := joint start.size
  let moving := fun (x y : Rat) (more : List (Measure n × MechSize)) =>
    (⟨out ++ [(p.name, J)], (start.push x).push y, eqs ++ more.toArray⟩ : PointsRead n)
  let given := [p.fixed.isSome, p.around.isSome, p.start.isSome, p.on.isSome].count true
  unless given = 1 ∧ p.at.isSome = (p.around.isSome || p.on.isSome) do
    refuse what "give fixed, or around with at, or start, or on with at"
  let (x, y) ← readPair what ((p.fixed <|> p.start <|> p.at).getD #[])
  if p.fixed.isSome then
    return if p.tolerance.isSome then
        moving x y [(.lin J.x, ⟨.place, x, tol⟩), (.lin J.y, ⟨.place, y, tol⟩)]
      else done ⟨{ zero with a := x }, { zero with a := y }⟩
  if let some c := p.around then
    let C ← findPoint out what c
    unless ps.any (fun q => q.name == c && q.fixed.isSome) do
      throw s!"{what}: \"{c}\" must be a fixed point"
    if x = 0 ∧ y = 0 then refuse what "at: the crank has no length"
    let N : MechPoint n := ⟨{ C.x with b := x, d := -y }, { C.y with b := y, d := x }⟩
    if p.tolerance.isNone then return done N
    unless decide (tol < max x.abs y.abs) do
      refuse what "with this tolerance the crank may have no length"
    -- The pin is where the nominal one is, up to an error that turns with the crank.
    let d := J.sub N
    let at_ := fun (f : Form n) => Approx.toRat 40 (f.evalF angle.cos angle.sin
      (Approx.tab n fun i => TrigBounds.toFloat (start.getD i 0)))
    let k := eqs.size
    return moving (at_ N.x) (at_ N.y)
      [(.lin d.x, ⟨.pin false k x y, 0, tol⟩), (.lin d.y, ⟨.pin true k x y, 0, tol⟩)]
  if p.tolerance.isSome then
    refuse what "only fixed points and points of the crank have a tolerance; give one to the links"
  let some two := p.on | return moving x y []
  unless two.size = 2 do refuse what "on: give two points"
  let A ← findPoint out what (two.getD 0 "")
  let B ← findPoint out what (two.getD 1 "")
  let d := B.sub A
  return done ⟨(A.x.addMul x d.x).addMul (-y) d.y, (A.y.addMul x d.y).addMul y d.x⟩

/-- Read the points, in order. `from_` is the first angle. -/
def readPoints (n : Nat) (ps : Array LinkagePointLit) (from_ : Rat) :
    Except String (PointsRead n) :=
  go {} ps.toList
where
  /-- Read the points that are left. -/
  go (R : PointsRead n) : List LinkagePointLit → Except String (PointsRead n)
    | [] => pure R
    | p :: rest => do
      go (← readPoint ps (TrigBounds.toFloat from_ * piFloat / 180) R p) rest

/-- The half-turn that holds an angle, and `t` there rounded down (`up = false`) or up. -/
def splitAngle (d : Rat) (up : Bool) : Nat × Rat :=
  let k := if up then (-(-((d - 90) / 180)).floor).toNat else ((d + 90) / 180).floor.toNat
  let r := d - 180 * k
  if r = 0 then (k, 0) else if r = 90 then (k, 1) else if r = -90 then (k, -1) else
    let t := Float.tan (TrigBounds.toFloat r * piFloat / 360)
    let q := (t * 1048576 + (if up then 1 else -1)).round.toInt64.toInt
    (k, max (-1) (min 1 (mkRat q 1048576)))

/-- The length of a link between two points, or of two fixed points (the root of a square), for an
angle limit. -/
def knownLength {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (P Q : MechPoint n) (lengths : List (Rat × Rat)) : Option (Rat × Rat) :=
  let d := P.sub Q
  let s := d.x.a * d.x.a + d.y.a * d.y.a
  let root := mkRat (Nat.sqrt s.num.toNat) (Nat.sqrt s.den)
  ((root, root) :: lengths).find? fun L => lengthOk S links P Q L

/-- The place of a point and the angle of the crank, for messages. -/
def whereAt {n : Nat} (p : Piece n) (d : Rat) (f : Form n) : String :=
  showF (TrigBounds.toFloat (evalQ d (p.form f)))

/-- Read a wanted path; `whole` is the range of angles of the certificate. -/
def readPath {n : Nat} (pts : List (String × MechPoint n)) (whole : Rat × Rat)
    (c : LinkagePathLit) : Except String (Path n) := do
  let what := s!"path {c.name}"
  if c.name.isEmpty then throw "paths: a name is empty"
  let P ← findPoint pts what c.point
  checkVector s!"{what}: within" #[c.within] 1
  let size := (c.corners.getD 0 #[]).size
  unless decide (2 ≤ c.corners.size) && (size == 2 || size == 3) do
    refuse what "give at least two corners, each [x, y] or [angle, x, y]"
  let timed := size == 3
  let corners : List Corner ← c.corners.toList.mapM fun v => do
    checkVector s!"{what}: corners" v size
    let at_ := fun i => vecEntry v (if timed then i else i - 1)
    pure (if timed then ⟨at_ 0, at_ 1, at_ 2⟩ else ⟨0, at_ 1, at_ 2⟩)
  let (a, b) ← match c.between with
    | some v => do
      if timed then refuse what "the corners have angles: leave out between"
      readPair s!"{what}: between" v
    | none => pure (if timed then ((corners.map (·.φ)).headD 0, (corners.map (·.φ)).getLastD 0)
        else whole)
  let W : Path n := ⟨P.x, P.y, corners.zip corners.tail, timed, c.within.toRat, a, b⟩
  unless W.ok do
    refuse what "within must not be negative, and the angles in order, from 0 to 720"
  if W.parts.any fun q => decide (q.1.x = q.2.x ∧ q.1.y = q.2.y) && !timed then
    refuse what "two corners that follow each other are the same"
  return W

/-- Read a link: its ends, its length and its tolerance. -/
def readLink {n : Nat} (pts : List (String × MechPoint n)) (i : Nat) (l : LinkageRodLit) :
    Except String (MechPoint n × MechPoint n × Rat × Rat) := do
  let what := s!"links[{i}]"
  let A ← findPoint pts what l.from
  let B ← findPoint pts what l.to
  checkVector what #[l.length] 1
  let L := l.length.toRat
  unless decide (0 < L) do refuse what "the length must be above 0"
  let t ← readTolerance what l.tolerance
  unless decide (t < L / 4) do
    refuse what "the tolerance must be below a quarter of the length"
  return (A, B, L, t)

/-- Read a guide: its equation. -/
def readGuide {n : Nat} (pts : List (String × MechPoint n)) (i : Nat) (g : LinkageGuideLit) :
    Except String (Measure n × MechSize) := do
  let what := s!"guides[{i}]"
  let P ← findPoint pts what g.point
  let (x, y) ← readPair what g.through
  let (u, v) ← readPair what g.direction
  if u = 0 ∧ v = 0 then refuse what "the direction is zero"
  let t ← readTolerance what g.tolerance
  return (.lin ((⟨u * y - v * x, 0, 0, fun _ => 0⟩ : Form n).addMul v P.x |>.addMul (-u) P.y),
    ⟨.place, 0, t * (u.abs + v.abs)⟩)

/-- Read a limit, with what it says of an extreme value. `full` tells whether the turn is a full
one. -/
def readMechLimit {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (lengths : List (Rat × Rat)) (pts : List (String × MechPoint n)) (full : Bool) (_ : Nat)
    (l : LinkageLimitLit) : Except String (LinkageLimit n × Option (String × LinkageReach n)) := do
  let what := s!"limit {l.name}"
  let numbers := l.min.toArray ++ l.max.toArray ++ l.reaches.toArray
  checkVector what numbers numbers.size
  let lo := l.min.map RatLit.toRat
  let hi := l.max.map RatLit.toRat
  let P ← readEach (fun _ p => findPoint pts what p) 0 l.points.toList
  let side := fun (A V : MechPoint n) => match knownLength S links A V lengths with
    | some x => pure x
    | none => refuse what "each side of the angle must be a link, or join two fixed points at a \
        distance that is a fraction"
  let q : LinkageLimit n ← match l.direction, P with
    | none, [P, Q] => pure (.distance P Q lo hi)
    | some d, [P] => do
      let (u, v) ← readPair what d
      pure (.position P u v lo hi)
    | none, [P, V, Q] => pure (.angle P V Q (← side P V) (← side Q V) lo hi)
    | _, _ => refuse what expected
  let is := match q with
    | .distance .. => "distance"
    | .position .. => "position"
    | .angle .. => "angle"
  unless l.type == is do refuse what expected
  unless q.ok S links do
    refuse what "give min, max or both, in order (a distance not below 0, an angle from 0 to 180 \
      degrees)"
  unless l.reaches.isSome = l.between.isSome do refuse what "give reaches and between together"
  let some r := l.reaches | return (q, none)
  let (x, y) ← readPair what (l.between.getD #[])
  let r : LinkageReach n := ⟨q, hi.isSome, r.toRat, x, y⟩
  unless full && lo.isSome != hi.isSome && decide (0 ≤ x ∧ x ≤ y ∧ y ≤ 720) &&
      r.up.ok S links && r.down.ok S links do
    refuse what "reaches needs a full turn, either min or max, and between with two angles in \
      order, from 0 to 720"
  return (q, some (l.name, r))
where
  /-- What a limit may be. -/
  expected : String := "expected \"distance\" with two points, \"position\" with one point and a \
    direction, or \"angle\" with three points"

/-- Read a wanted path and test it on every piece. -/
def checkPath {n : Nat} (S : System n) (ps : List (Nat × Piece n))
    (pts : List (String × MechPoint n)) (whole : Rat × Rat) (_ : Nat) (c : LinkagePathLit) :
    Except String { w : Path n // w.ok = true ∧ w.leaves S ps = none } := do
  let W ← readPath pts whole c
  if hw : W.ok = true then
    match hl : W.leaves S ps with
    | none => return ⟨W, hw, hl⟩
    | some (k, p, d) =>
      let place := s!"path {c.name}: at the crank angle {showF (degreesF p.odd (p.t₀ + d))}° \
        the point is at ({whereAt p d W.x}, {whereAt p d W.y})"
      throw (if W.near p k 0 d 0 then
          notProved s!"{place}, too near to the largest distance: give more room"
        else s!"{place}, too far from where it is wanted")
  else throw "paths: the check failed"

/-- Test an extreme value on every piece. -/
def checkReach {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (ps : List (Nat × Piece n)) (_ : Nat) (x : String × LinkageReach n) :
    Except String { r : LinkageReach n // r.ok S links ps = true } := do
  let r := x.2
  if hr : r.ok S links ps = true then return ⟨r, hr⟩
  -- The extreme value seen, for the message.
  let seen := r.l.seen (ps.map (·.2))
  let (v, φ) := if r.greatest then seen.2 else seen.1
  throw s!"limit {x.1}: the {if r.greatest then "greatest" else "least"} value found is {showF v}, \
    at the crank angle {showF φ}°: this does not fit reaches {showShort r.value} between \
    {showShort r.a}° and {showShort r.b}°, or is too near to it"

/-- Validate a raw `linkage` certificate. -/
def verifyLinkage (c : LinkageLit) (wide : Rat := widest) : Except String VerifiedLinkage := do
  unless c.kind = "linkage" do throw s!"kind: expected \"linkage\", got \"{c.kind}\""
  let n := c.size
  let moving := c.points.toList.countP fun p => p.start.isSome
  if moving = 0 then throw "points: at least one moving joint (with \"start\") is needed"
  let (a, b) ← readPair "turn" #[c.turn.from, c.turn.to]
  unless decide (0 ≤ a ∧ a < b ∧ b ≤ a + 360 ∧ a < 360) do
    throw "turn: need 0 ≤ from < 360 and from < to ≤ from + 360 (degrees)"
  let ⟨pts, st, pinned⟩ ← readPoints n c.points a
  let guides := c.guides.getD #[]
  unless c.links.size + guides.size = 2 * moving do
    throw s!"{moving} moving joints need {2 * moving} links and guides together, got \
      {c.links.size + guides.size}: with fewer the mechanism is loose, with more it is locked"
  let rods ← readEach (readLink pts) 0 c.links.toList
  let lines ← readEach (readGuide pts) 0 guides.toList
  let links : List (MechPoint n × MechPoint n × Fin n) := rods.zipIdx.filterMap fun (l, i) =>
    if h : pinned.size + i < n then some (l.1, l.2.1, ⟨pinned.size + i, h⟩) else none
  let lengths := rods.map fun (_, _, L, t) => (L - t - 2 * t ^ 2 / L, L + t)
  let bars : List (Measure n × MechSize) := rods.map fun (A, B, L, t) =>
    (distMeasure A B, ⟨.length, L, t⟩)
  let E := pinned ++ (bars ++ lines).toArray
  let equation := fun (k : Fin n) => E.getD k (.lin ⟨0, 0, 0, fun _ => 0⟩, ⟨.place, 0, 0⟩)
  let sizes : Fin n → MechSize := fun k => (equation k).2
  let S : System n :=
    { m := fun k => (equation k).1, v := fun k => (sizes k).value, tol := fun k => (sizes k).slack }
  let asked := (c.limits.getD #[]).toList
  let read ← readEach (readMechLimit S links lengths pts (b = a + 360)) 0 asked
  let limits := read.map (·.1)
  let names := asked.map (·.name)
  if names.any (· == "") then throw "limits: a name is empty"
  unless decide names.Nodup do throw "limits: a name is given twice"
  checkVector "startWithin" #[c.startWithin] 1
  let within := c.startWithin.toRat
  unless decide (0 < within) do throw "startWithin: must be above 0"
  let start : Fin n → Rat := fun i => st.getD i 0
  let (k, ts) := splitAngle a false
  let (kEnd, te) := if b = a + 360 then (k + 2, ts) else splitAngle b true
  let Ls := limits.map LinkageLimit.limit
  let wanted := (c.paths.getD #[]).toList
  let reached := read.filterMap (·.2)
  let wide := if wanted.isEmpty && reached.isEmpty then wide else min wide closeWidth
  let x₀ := Approx.tab n fun i => TrigBounds.toFloat (st.getD i 0)
  let ps ← match march S Ls wide (b = a + 360) kEnd te maxPieces k ts (min firstHalf wide) x₀
      none #[] with
    | .ok ps => pure ps.toList
    | .error (.stuck odd t) =>
      throw s!"no motion was found past the crank angle {showF (degreesF odd t)}°: the loops do \
        not close there, the mechanism is at a dead point (a singular position), or \"start\" is \
        too far from a position where it can be assembled{if S.exact then "" else
          ", or this may happen within the tolerances"}"
    | .error (.broken odd t i v) =>
      let value := (limits[i]?.map (·.shown v)).getD 0
      throw s!"limit {names.getD i ""} is broken: the value is {showF value} at the crank angle \
        {showF (degreesF odd t)}°"
    | .error (.tight odd t i) =>
      throw (notProved s!"limit {names.getD i ""} is nearly reached at the crank angle \
        {showF (degreesF odd t)}°: give a little more room")
  match ps with
  | [] => throw "the search found no piece"
  | p :: qs =>
    unless startOk S p start within do
      let far := (List.finRange n).map fun i => showShort (evalQ (-p.h) (p.x i))
      throw s!"at the first angle the joints are at ({", ".intercalate far}), not within \
        {showShort within} of \"start\""
    if h : (0 < n ∧ 0 ≤ a ∧ a < b ∧ b ≤ a + 360) ∧ pinsOk sizes = true ∧ chainOk S Ls p qs = true ∧
        rangeOk S k a b p qs = true ∧ startOk S p start within = true ∧
        ∀ l ∈ limits, l.ok S links = true then
      let ps' := indexed k p qs
      let paths ← readEach (checkPath S ps' pts (a, b)) 0 wanted
      let reaches ← readEach (checkReach S links ps') 0 reached
      if ht : (paths.isEmpty = true ∧ reaches.isEmpty = true) ∨ b = a + 360 ∧ a < 360 then
        return ⟨n, S, sizes, links, limits, a, b, k, p, qs, start, within, h.1,
          fun _ => ⟨rfl, rfl⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2, paths, reaches, ht, names, limits.map fun l =>
            let x := l.seen ps
            (x.1.1, x.2.1)⟩
      throw "paths need a full turn of the crank (to = from + 360)"
    else if b = a + 360 then
      throw "after a full turn of the crank, the joints are not back at their first position"
    else throw (notProved "the pieces found do not cover the whole range")

/-- `verifyLinkage` of a certificate's JSON value. -/
def verifyLinkageOfJson (j : Json) : Except String VerifiedLinkage := do
  let c ← fromJson? (α := LinkageLit) j
  verifyLinkage c

/-- Parse a JSON string and `verifyLinkage` it. -/
def verifyLinkageJson (s : String) : Except String VerifiedLinkage := do
  let j ← Json.parse s
  verifyLinkageOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalLinkage

open Englib.Run Englib.Cert

/-- Checks `linkage` certificates. -/
def checkLinkage : KindCheck := .json fun j => do
  let V ← verifyLinkageOfJson j
  let seen := (V.names.zip V.seen).map fun (s, r) => s!"{s} seen from {showF r.1} to {showF r.2}"
  let limits := if seen.isEmpty then "" else
    s!"; every limit kept: {", ".intercalate seen}"
  let range := if V.to = V.from_ + 360 then "over a full turn of the crank, and back to the start"
    else s!"for every crank angle from {showDec V.from_ 6}° to {showDecUp V.to 6}°"
  let sizes := (List.finRange V.n).map V.sizes
  let more := if V.paths.isEmpty && V.reaches.isEmpty then "" else
    s!"; {V.paths.length} wanted paths kept, {V.reaches.length} extreme values where asked"
  let which := if sizes.any fun z => decide (0 < z.tol) then
    ", for all lengths and places within their tolerances" else ""
  pure ("moves-within-limits",
    s!"  (the loops close {range}{which}, on one continuous branch without a singular \
      position{limits}{more}; \
      {V.qs.length + 1} pieces); ",
    ["the lengths and places are those of the real mechanism (rigid links, no play)",
      "links that could hit each other are covered only where a distance is asked",
      "nothing is said about forces or speeds"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "linkage", check := checkLinkage }]

end Englib.Cert.Kinds.MechanicalLinkage

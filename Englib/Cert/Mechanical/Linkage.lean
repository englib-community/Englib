/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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
      (match S.m k with
        | .dot X₁ Y₁ X₂ Y₂ => sameForm X₁ (A.sub B).x && sameForm Y₁ (A.sub B).y &&
          sameForm X₂ (A.sub B).x && sameForm Y₂ (A.sub B).y
        | .lin _ => false) &&
      ((samePoint P A && samePoint Q B) || (samePoint P B && samePoint Q A))

/-- A limit that can be asked: bounds in order; not negative for a distance; from 0° to 180° and
between known lengths for an angle. -/
def LinkageLimit.ok {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n)) :
    LinkageLimit n → Bool
  | .distance _ _ lo hi => (lo.isSome || hi.isSome) && lo.all (fun a => decide (0 ≤ a)) &&
      hi.all (fun b => decide (0 ≤ b)) && lo.all fun a => hi.all fun b => decide (a ≤ b)
  | .position _ ux uy lo hi => (lo.isSome || hi.isSome) && decide (ux ≠ 0 ∨ uy ≠ 0) &&
      lo.all fun a => hi.all fun b => decide (a ≤ b)
  | .angle P V Q a b lo hi => (lo.isSome || hi.isSome) &&
      decide ((0 < a.1 ∧ a.1 ≤ a.2) ∧ 0 < b.1 ∧ b.1 ≤ b.2) &&
      lo.all (fun d => decide (0 ≤ d ∧ d ≤ 180)) && hi.all (fun d => decide (0 ≤ d ∧ d ≤ 180)) &&
      (lo.all fun a => hi.all fun b => decide (a ≤ b)) && lengthOk S links P V a &&
      lengthOk S links Q V b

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

/-- The lowest and the highest value seen at the ends and in the middle of the pieces. -/
def LinkageLimit.seen {n : Nat} (l : LinkageLimit n) (ps : List (Piece n)) : Float × Float :=
  let vs := ps.flatMap fun p => [-p.h, 0, p.h].map fun d => l.shown (evalQ d (p.meas l.limit.m))
  match vs with
  | [] => (0, 0)
  | v :: vs => vs.foldl (fun r x => (min r.1 x, max r.2 x)) (v, v)

/-- Find a point by its name. -/
def findPoint {n : Nat} (ps : List (String × MechPoint n)) (what name : String) :
    Except String (MechPoint n) :=
  match ps.lookup name with
  | some P => pure P
  | none => throw s!"{what}: there is no point \"{name}\" (a point must come before those that \
      name it)"

/-- Read two numbers. -/
def readPair (what : String) (a : Array RatLit) : Except String (Rat × Rat) := do
  checkVector what a 2
  return (vecEntry a 0, vecEntry a 1)

/-- Read a tolerance: 0 when it is left out. -/
def readTolerance (what : String) (t : Option RatLit) : Except String Rat := do
  let some t := t | return 0
  checkVector s!"{what}: tolerance" #[t] 1
  unless decide (0 ≤ t.toRat) do throw s!"{what}: the tolerance must not be negative"
  return t.toRat

/-- The number of coordinates of the joints: a pivot or a pin of the crank with a tolerance counts
as a joint, whose place is fixed by equations of its own. -/
def LinkageLit.size (c : LinkageLit) : Nat :=
  2 * c.points.toList.countP fun p => p.start.isSome || p.tolerance.isSome

/-- Read the points, in order: their places, the first positions of the joints, and the equations of
the pivots and pins that have a tolerance. `from_` is the first angle. -/
def readPoints (n : Nat) (ps : Array LinkagePointLit) (from_ : Rat) :
    Except String (List (String × MechPoint n) × Array Rat × Array (Measure n × MechSize)) := do
  let zero : Form n := ⟨0, 0, 0, fun _ => 0⟩
  let mut out : List (String × MechPoint n) := []
  let mut start : Array Rat := #[]
  let mut eqs : Array (Measure n × MechSize) := #[]
  let joint := fun (i : Nat) => (⟨{ zero with e := fun j => if j.val = i then 1 else 0 },
    { zero with e := fun j => if j.val = i + 1 then 1 else 0 }⟩ : MechPoint n)
  let angle := TrigBounds.toFloat from_ * piFloat / 180
  for p in ps do
    let what := s!"point {p.name}"
    let tol ← readTolerance what p.tolerance
    let P : MechPoint n ← match p.fixed, p.around, p.start, p.on, p.at with
      | some f, none, none, none, none => do
        let (x, y) ← readPair what f
        if p.tolerance.isSome then
          let J := joint start.size
          start := (start.push x).push y
          eqs := (eqs.push (.lin J.x, ⟨.place, x, tol⟩)).push (.lin J.y, ⟨.place, y, tol⟩)
          pure J
        else pure ⟨{ zero with a := x }, { zero with a := y }⟩
      | none, some c, none, none, some r => do
        let C ← findPoint out what c
        unless ps.any (fun q => q.name == c && q.fixed.isSome) do
          throw s!"{what}: \"{c}\" must be a fixed point"
        let (u, v) ← readPair s!"{what}: at" r
        if u = 0 ∧ v = 0 then throw s!"{what}: at: the crank has no length"
        if p.tolerance.isSome then
          unless decide (tol < max u.abs v.abs) do
            throw s!"{what}: with this tolerance the crank may have no length"
          -- The pin is where the nominal one is, up to an error that turns with the crank.
          let J := joint start.size
          let N : MechPoint n := ⟨{ C.x with b := u, d := -v }, { C.y with b := v, d := u }⟩
          let d := J.sub N
          let at_ := fun (f : Form n) => Approx.toRat 40 (f.evalF angle.cos angle.sin
            (Approx.tab n fun i => TrigBounds.toFloat (start.getD i 0)))
          let k := eqs.size
          eqs := (eqs.push (.lin d.x, ⟨.pin false k u v, 0, tol⟩)).push
            (.lin d.y, ⟨.pin true k u v, 0, tol⟩)
          start := (start.push (at_ N.x)).push (at_ N.y)
          pure J
        else pure ⟨{ C.x with b := u, d := -v }, { C.y with b := v, d := u }⟩
      | none, none, some s, none, none => do
        let (x, y) ← readPair s!"{what}: start" s
        if p.tolerance.isSome then
          throw s!"{what}: a moving joint has no tolerance of its own; give one to its links"
        let J := joint start.size
        start := (start.push x).push y
        pure J
      | none, none, none, some two, some r => do
        if p.tolerance.isSome then
          throw s!"{what}: a point given by \"on\" has no tolerance; join it by links that have one"
        unless two.size = 2 do throw s!"{what}: on: give two points"
        let A ← findPoint out what (two.getD 0 "")
        let B ← findPoint out what (two.getD 1 "")
        let (a, b) ← readPair s!"{what}: at" r
        let d := B.sub A
        pure ⟨(A.x.addMul a d.x).addMul (-b) d.y, (A.y.addMul a d.y).addMul b d.x⟩
      | _, _, _, _, _ => throw s!"{what}: give fixed, or around with at, or start, or on with at"
    if (out.lookup p.name).isSome then throw s!"points: the name \"{p.name}\" is given twice"
    out := out ++ [(p.name, P)]
  return (out, start, eqs)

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

/-- Validate a raw `linkage` certificate. -/
def verifyLinkage (c : LinkageLit) (wide : Rat := widest) : Except String VerifiedLinkage := do
  unless c.kind = "linkage" do throw s!"kind: expected \"linkage\", got \"{c.kind}\""
  let n := c.size
  let moving := c.points.toList.countP fun p => p.start.isSome
  if moving = 0 then throw "points: at least one moving joint (with \"start\") is needed"
  checkVector "turn" #[c.turn.from, c.turn.to] 2
  let a := c.turn.from.toRat
  let b := c.turn.to.toRat
  unless decide (0 ≤ a ∧ a < b ∧ b ≤ a + 360 ∧ a < 360) do
    throw "turn: need 0 ≤ from < 360 and from < to ≤ from + 360 (degrees)"
  let (pts, st, pinned) ← readPoints n c.points a
  let mut links : List (MechPoint n × MechPoint n × Fin n) := []
  let mut eqs := pinned
  let mut lengths : List (Rat × Rat) := []
  let guides := c.guides.getD #[]
  unless c.links.size + guides.size = 2 * moving do
    throw s!"{moving} moving joints need {2 * moving} links and guides together, got \
      {c.links.size + guides.size}: with fewer the mechanism is loose, with more it is locked"
  for l in c.links, i in [0:c.links.size] do
    let what := s!"links[{i}]"
    let A ← findPoint pts what l.from
    let B ← findPoint pts what l.to
    checkVector s!"{what}.length" #[l.length] 1
    let L := l.length.toRat
    unless decide (0 < L) do throw s!"{what}: the length must be above 0"
    let t ← readTolerance what l.tolerance
    unless decide (t < L / 4) do
      throw s!"{what}: the tolerance must be below a quarter of the length"
    if h : eqs.size < n then links := links ++ [(A, B, ⟨eqs.size, h⟩)]
    lengths := lengths ++ [(L - t - 2 * t ^ 2 / L, L + t)]
    eqs := eqs.push (distMeasure A B, ⟨.length, L, t⟩)
  for g in guides, i in [0:guides.size] do
    let what := s!"guides[{i}]"
    let P ← findPoint pts what g.point
    let (x, y) ← readPair s!"{what}.through" g.through
    let (u, v) ← readPair s!"{what}.direction" g.direction
    if u = 0 ∧ v = 0 then throw s!"{what}: the direction is zero"
    let t ← readTolerance what g.tolerance
    eqs := eqs.push (.lin ((⟨u * y - v * x, 0, 0, fun _ => 0⟩ : Form n).addMul v P.x
      |>.addMul (-u) P.y), ⟨.place, 0, t * (u.abs + v.abs)⟩)
  let E := eqs
  let equation := fun (k : Fin n) => E.getD k (.lin ⟨0, 0, 0, fun _ => 0⟩, ⟨.place, 0, 0⟩)
  let sizes : Fin n → MechSize := fun k => (equation k).2
  let S : System n :=
    { m := fun k => (equation k).1, v := fun k => (sizes k).value, tol := fun k => (sizes k).slack }
  let mut limits : List (LinkageLimit n) := []
  let mut names : List String := []
  for l in c.limits.getD #[] do
    let what := s!"limit {l.name}"
    for v in [l.min, l.max] do
      if let some x := v then checkVector what #[x] 1
    let lo := l.min.map RatLit.toRat
    let hi := l.max.map RatLit.toRat
    let P ← l.points.toList.mapM fun p => findPoint pts what p
    let q : LinkageLimit n ← match l.type, P, l.direction with
      | "distance", [P, Q], none => pure (.distance P Q lo hi)
      | "position", [P], some d => do
        let (u, v) ← readPair s!"{what}: direction" d
        pure (.position P u v lo hi)
      | "angle", [P, V, Q], none =>
        match knownLength S links P V lengths, knownLength S links Q V lengths with
        | some x, some y => pure (.angle P V Q x y lo hi)
        | _, _ => throw s!"{what}: each side of the angle must be a link, or join two fixed points \
            at a distance that is a fraction"
      | _, _, _ => throw s!"{what}: expected \"distance\" with two points, \"position\" with one \
          point and a direction, or \"angle\" with three points"
    unless q.ok S links do
      throw s!"{what}: give min, max or both, in order (a distance not below 0, an angle from 0 to \
        180 degrees)"
    limits := limits ++ [q]
    names := names ++ [l.name]
  if names.any (· == "") then throw "limits: a name is empty"
  unless decide names.Nodup do throw "limits: a name is given twice"
  checkVector "startWithin" #[c.startWithin] 1
  let within := c.startWithin.toRat
  unless decide (0 < within) do throw "startWithin: must be above 0"
  let start : Fin n → Rat := fun i => st.getD i 0
  let (k, ts) := splitAngle a false
  let (kEnd, te) := if b = a + 360 then (k + 2, ts) else splitAngle b true
  let Ls := limits.map LinkageLimit.limit
  let x₀ := Approx.tab n fun i => TrigBounds.toFloat (st.getD i 0)
  let ps ← match march S Ls wide (b = a + 360) kEnd te maxPieces k ts (min firstHalf wide) x₀ none #[] with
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
      return ⟨n, S, sizes, links, limits, a, b, k, p, qs, start, within, h.1,
        fun _ => ⟨rfl, rfl⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2, names, limits.map (·.seen ps)⟩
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
  let which := if sizes.any fun z => decide (0 < z.tol) then
    ", for all lengths and places within their tolerances" else ""
  pure ("moves-within-limits",
    s!"  (the loops close {range}{which}, on one continuous branch without a singular \
      position{limits}; \
      {V.qs.length + 1} pieces); ",
    ["the lengths and places are those of the real mechanism (rigid links, no play)",
      "links that could hit each other are covered only where a distance is asked",
      "nothing is said about forces or speeds"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "linkage", check := checkLinkage }]

end Englib.Cert.Kinds.MechanicalLinkage

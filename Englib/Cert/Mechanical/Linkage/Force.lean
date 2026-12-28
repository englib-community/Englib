/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Linkage.Force.Search
public import Englib.Cert.Mechanical.Linkage
public import Englib.Cert.Mechanical.Vibration.Response

/-!
# Certificates: forces in a planar linkage at every angle of its crank

```json
{ "kind": "linkage-forces",
  "points": [ {"name": "O", "fixed": [0, 0]}, {"name": "A", "around": "O", "at": [0.05, 0]},
              {"name": "B", "start": [0.25, 0]} ],
  "links": [ {"from": "A", "to": "B", "length": 0.2} ],
  "guides": [ {"point": "B", "through": [0, 0], "direction": [1, 0]} ],
  "turn": {"from": 0, "to": 360}, "startWithin": 0.001,
  "speed": [1500, 1500], "unit": "rpm", "gravity": [0, -9.81],
  "bodies": [ {"name": "crank", "points": ["O", "A"]},
              {"name": "rod", "points": ["A", "B"], "mass": 0.4, "centre": [0.3, 0],
               "inertia": 0.002},
              {"name": "piston", "slides": "B", "mass": 0.5} ],
  "loads": [ {"body": "piston", "force": [-1, 0],
              "table": [[0, 800], [180, 0], [360, 800]]} ],
  "forceLimits": [ {"name": "pin A", "type": "pin-force", "body": "rod", "point": "A", "max": 1500},
                   {"name": "motor", "type": "torque", "min": -40, "max": 40} ] }
```

The mechanism is described as in a `linkage` certificate, over a full turn, in metres, kilograms and
seconds. The crank turns counter-clockwise at a constant speed, any value from the first to the
second number of `speed`. The bodies joined at a point act on each other through a pin without
friction; a body that `slides` is held by its guide, which pushes across it and keeps it from
turning; the motor drives the crank.

The certificate holds the question only: the checker follows the motion, its velocities and
accelerations, and the forces, and checks every step with whole numbers.

## Main definitions

* `Cert.LinkageForcesLit`, `Cert.VerifiedLinkageForces`, `Cert.verifyLinkageForcesJson`.

## Main statements

* `Cert.VerifiedLinkageForces.forces` (in `Meaning`): **at every moment and for every speed of the
  range, the equations of Newton and Euler have exactly one solution, and it keeps every limit**.

## Tags

certificate, JSON, kinetostatics, linkage, pin force, torque, slider-crank, inertia
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One rigid body. -/
structure LinkageBodyLit where
  /-- Its name. -/
  name : String
  /-- The points that belong to it: for the crank its centre and its pins, for a rod the ends of a
  link first. -/
  points : Option (Array String) := none
  /-- For a body that does not turn: the point that slides on a guide. -/
  slides : Option String := none
  /-- Mass (kg); none for a body without mass. -/
  mass : Option RatLit := none
  /-- Centre of mass: for the crank its place when the crank is at 0°, seen from the centre; for a
  rod with the first two points `P, Q`, `[a, b]` stands for `P + a (Q − P) + b (Q − P turned by
  90°)`; for a sliding body its place seen from the sliding point (`[0, 0]` when left out). -/
  centre : Option (Array RatLit) := none
  /-- Moment of inertia about the centre of mass (kg m²). -/
  inertia : Option RatLit := none
  deriving FromJson

/-- One load. -/
structure LinkageLoadLit where
  /-- The body on which it acts. -/
  body : String
  /-- The point where a force acts (the centre of mass when left out). -/
  «at» : Option String := none
  /-- A force (N). -/
  force : Option (Array RatLit) := none
  /-- A couple (N m), counter-clockwise. -/
  moment : Option RatLit := none
  /-- Pairs of an angle of the crank (degrees, from 0 to 360) and a factor of the load; the factor
  is linear between them, and may jump where an angle is given twice. -/
  table : Option (Array (Array RatLit)) := none
  deriving FromJson

/-- One limit on forces, velocities or accelerations. -/
structure LinkageForceLimitLit where
  /-- Its name. -/
  name : String
  /-- `"pin-force"`, `"guide-force"`, `"guide-moment"`, `"torque"`, `"speed"`, `"acceleration"`,
  `"turning-speed"` or `"turning-acceleration"`. -/
  type : String
  /-- The body. -/
  body : Option String := none
  /-- The point. -/
  point : Option String := none
  /-- Lowest value allowed (`torque` and `guide-moment` only). -/
  min : Option RatLit := none
  /-- Highest value allowed. -/
  max : Option RatLit := none
  deriving FromJson

/-- The part of a `linkage-forces` certificate that a `linkage` certificate does not have. -/
structure LinkageForcesLit where
  /-- Must be `"linkage-forces"`. -/
  kind : String
  /-- Lowest and highest speed of the crank. -/
  speed : Array RatLit
  /-- `"rad/s"`, `"Hz"` or `"rpm"`. -/
  unit : String
  /-- Acceleration of gravity (m/s²); none when left out. -/
  gravity : Option (Array RatLit) := none
  /-- The bodies. -/
  bodies : Array LinkageBodyLit
  /-- The loads. -/
  loads : Option (Array LinkageLoadLit) := none
  /-- The limits on forces, velocities and accelerations. -/
  forceLimits : Array LinkageForceLimitLit
  deriving FromJson

open Linkage

/-- The vector `(dx, dy)` always has the length `L`: it is, up to its sign, the vector of a link of
this length. -/
def vectorOk {n : Nat} (S : System n) (dx dy : Form n) (L : Rat) : Bool :=
  let zero : Form n := ⟨0, 0, 0, fun _ => 0⟩
  (List.finRange n).any fun k => decide (S.v k = L ^ 2) &&
    (isSquareOf (S.m k) dx dy ||
      isSquareOf (S.m k) (zero.addMul (-1) dx) (zero.addMul (-1) dy))

/-- A body with possible values: no negative mass or inertia, and a turning vector of known
length. -/
def bodyOk {n : Nat} (S : System n) (b : Body n) : Bool :=
  decide (0 ≤ b.m) && decide (0 ≤ b.I) &&
    match b.turn with
    | .rod dx dy L => decide (0 < L) && vectorOk S dx dy L
    | _ => true

/-- The sectors follow each other from `lo` to 360°, each with a width. -/
def sectorsOk {n : Nat} (lo : Rat) : List (Sector n) → Bool
  | [] => decide (lo = 360)
  | σ :: rest => decide (σ.lo = lo) && decide (σ.lo < σ.hi) && sectorsOk σ.hi rest

/-- A verified certificate. -/
structure VerifiedLinkageForces where
  /-- The mechanism and its motion. -/
  V : VerifiedLinkage
  /-- Number of bodies. -/
  B : Nat
  /-- The bodies, the reactions and the loads. -/
  M : Machine V.n B
  /-- The limits. -/
  Ls : List (ForceLimit V.n (3 * B))
  /-- The unit of the speed. -/
  unit : FreqUnit
  /-- Lowest speed, in `unit`. -/
  lo : Rat
  /-- Highest speed, in `unit`. -/
  hi : Rat
  /-- A fraction at or below the lowest speed in rad/s. -/
  ω₀ : Rat
  /-- A fraction at or above the highest speed in rad/s. -/
  ω₁ : Rat
  /-- **Proof**: the crank makes a full turn. -/
  hFull : V.to = V.from_ + 360
  /-- **Proof**: the first angle is below 360°. -/
  hFrom : V.from_ < 360
  /-- **Proof**: the speeds are positive and in order. -/
  hSpeed : 0 < lo ∧ lo ≤ hi
  /-- **Proof**: `ω₀` and `ω₁` hold them. -/
  hOmega : 0 ≤ ω₀ ∧ ω₀ ≤ unit.factorLo * lo ∧ unit.factorHi * hi ≤ ω₁ ∧ 0 < ω₁
  /-- **Proof**: there are bodies and limits. -/
  hSome : 0 < B ∧ Ls ≠ []
  /-- **Proof**: the bodies have possible values. -/
  hBodies : ∀ i, bodyOk V.S (M.bodies i) = true
  /-- **Proof**: the sectors of the loads fill the turn. -/
  hSectors : sectorsOk 0 M.sectors = true
  /-- **Proof**: the limits can be asked. -/
  hLimits : ∀ l ∈ Ls, l.valid = true
  /-- **Proof**: every piece of the turn is covered by parts that pass the check. -/
  covered : ∀ e ∈ indexed V.k V.p V.qs,
    ForceCovered V.S M Ls ω₀ ω₁ e.2 (e.2.tight V.S) e.1 (-e.2.h) e.2.h
  /-- Names of the limits (for the report). -/
  names : List String
  /-- For each limit, the value that uses most of it, and its angle (for the report). -/
  seen : List (Float × Float × Float)

/-- A body as read, with what is needed to join it to others. -/
structure ReadBody (n : Nat) where
  /-- Its name. -/
  name : String
  /-- The body. -/
  body : Body n
  /-- The names of its points. -/
  points : List String
  /-- It is the crank. -/
  crank : Bool
  /-- It slides: the direction across its guide. -/
  guide : Option (Rat × Rat)

/-- The place `P + a (Q − P) + b (Q − P turned by 90°)`. -/
def MechPoint.onBody {n : Nat} (P Q : MechPoint n) (a b : Rat) : MechPoint n :=
  let d := Q.sub P
  ⟨(P.x.addMul a d.x).addMul (-b) d.y, (P.y.addMul a d.y).addMul b d.x⟩

/-- `P` turns with the crank around `C`. -/
def turnsAround {n : Nat} (P C : MechPoint n) : Bool :=
  let d := P.sub C
  isConst C.x && isConst C.y && decide (d.x.a = 0 ∧ d.y.a = 0 ∧ d.y.b = -d.x.d ∧ d.y.d = d.x.b) &&
    (List.finRange n).all fun i => decide (d.x.e i = 0 ∧ d.y.e i = 0)

/-- A point given `on` the first two points `A`, `Q` of a body, named first in `names`. -/
def onThem {n : Nat} (names : List String) (A Q D : MechPoint n) (l : LinkagePointLit) : Bool :=
  let two := (l.on.getD #[]).toList
  let r := l.at.getD #[]
  let (a, b) := (vecEntry r 0, vecEntry r 1)
  (two == names.take 2 && samePoint D (A.onBody Q a b)) ||
    (two == (names.take 2).reverse && samePoint D (A.onBody Q (1 - a) (-b)))

/-- A point, with its name, that is fixed to the body of `A` and `Q`: placed on it, or linked to
both. -/
def fixedTo {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (lengths : List (Rat × Rat)) (lits : Array LinkagePointLit) (names : List String)
    (A Q : MechPoint n) (x : MechPoint n × String) : Bool :=
  (lits.find? (·.name == x.2)).any (onThem names A Q x.1) ||
    ((knownLength S links x.1 A lengths).isSome && (knownLength S links x.1 Q lengths).isSome)

/-- Read one body. -/
def readBody {n : Nat} (S : System n) (links : List (MechPoint n × MechPoint n × Fin n))
    (lengths : List (Rat × Rat)) (pts : List (String × MechPoint n)) (lits : Array LinkagePointLit)
    (guides : Array LinkageGuideLit) (b : LinkageBodyLit) : Except String (ReadBody n) := do
  let what := s!"body {b.name}"
  if b.name = "" then throw "bodies: a name is empty"
  let m ← match b.mass with
    | none => pure 0
    | some m => do
      checkVector s!"{what}: mass" #[m] 1
      unless decide (0 < m.toRat) do refuse what "the mass must be above 0 (leave it out for a \
        body without mass)"
      pure m.toRat
  let I ← match b.inertia with
    | none => pure 0
    | some I => do
      checkVector s!"{what}: inertia" #[I] 1
      unless decide (0 < I.toRat) do refuse what "the moment of inertia must be above 0"
      if m = 0 then refuse what "a moment of inertia needs a mass"
      pure I.toRat
  let centre ← match b.centre with
    | none => pure none
    | some c => do pure (some (← readPair s!"{what}: centre" c))
  match b.slides, b.points with
  | some p, none => do
    let P ← findPoint pts what p
    let some g := guides.find? (·.point == p)
      | throw s!"{what}: the point \"{p}\" slides on no guide"
    if b.inertia.isSome then refuse what "a body that slides does not turn: leave out inertia"
    let (u, v) ← readPair "guides: direction" g.direction
    let (x, y) := centre.getD (0, 0)
    pure ⟨b.name, ⟨m, 0, { P.x with a := P.x.a + x }, { P.y with a := P.y.a + y }, .none⟩, [p],
      false, some (-v, u)⟩
  | none, some ps => do
    let names := ps.toList
    unless decide names.Nodup do refuse what "a point is given twice"
    let P ← names.mapM fun p => findPoint pts what p
    match P with
    | A :: Q :: rest =>
      -- The crank: a fixed centre, and points that turn around it.
      let c := P.find? fun C => isConst C.x && isConst C.y &&
        P.all fun D => samePoint C D || turnsAround D C
      match c with
      | some C =>
        if m ≠ 0 && centre.isNone then refuse what "give its centre of mass"
        let (u, v) := centre.getD (0, 0)
        pure ⟨b.name, ⟨m, I, { C.x with b := u, d := -v }, { C.y with b := v, d := u }, .crank⟩,
          names, true, none⟩
      | none =>
        let some L := knownLength S links Q A lengths
          | refuse what "its first two points must be the ends of a link (or its first point \
              the centre of the crank, and the others points of the crank)"
        let isFixed := fixedTo S links lengths lits names A Q
        if let some x := (rest.zip (names.drop 2)).find? (!isFixed ·) then
          throw s!"{what}: the point \"{x.2}\" is not fixed to it: say that it is \"on\" \
            its first two points, or link it to both"
        if m ≠ 0 && centre.isNone then refuse what "give its centre of mass"
        if m ≠ 0 && b.inertia.isNone then refuse what "give its moment of inertia"
        let (a, b') := centre.getD (0, 0)
        let G := A.onBody Q a b'
        let d := Q.sub A
        pure ⟨b.name, ⟨m, I, G.x, G.y, .rod d.x d.y L.1⟩, names, false, none⟩
    | _ => refuse what "give at least two points"
  | _, _ => refuse what "give either points, or slides"

/-- A pin: the body on which a force acts, the body or the frame that gives it, and the point. -/
structure Pin where
  /-- Number of the body. -/
  on : Nat
  /-- Number of the other body; the frame when there is none. -/
  by_ : Option Nat
  /-- Name of the point. -/
  point : String

/-- The pins: a point of several bodies joins each of them to the first one, a fixed point joins
each to the frame. -/
def readPins {n : Nat} (pts : List (String × MechPoint n)) (bs : List (ReadBody n)) : List Pin :=
  pts.flatMap fun (name, P) =>
    let here := (bs.zipIdx.filter fun (b, _) => b.points.contains name).map (·.2)
    if isConst P.x && isConst P.y then here.map fun i => ⟨i, none, name⟩
    else match here with
      | [] => []
      | i :: rest => rest.map fun j => ⟨j, some i, name⟩

/-- A table of factors: the breakpoints. -/
def readTable (what : String) (t : Array (Array RatLit)) : Except String (List (Rat × Rat)) := do
  let mut out : List (Rat × Rat) := []
  for r in t do out := out ++ [← readPair s!"{what}: table" r]
  let ok := (out.zip (out.drop 1)).all fun (a, b) => decide (a.1 ≤ b.1)
  unless ok && (out.head?.map (·.1)) = some 0 && (out.getLast?.map (·.1)) = some 360 do
    refuse what "the angles of the table must grow from 0 to 360"
  return out

/-- The factor `k₀ + k₁ φ` of a table between two angles that have no breakpoint between them. -/
def factorOn (t : List (Rat × Rat)) (lo hi : Rat) : Rat × Rat :=
  match (t.zip (t.drop 1)).find? fun (a, b) => decide (a.1 ≤ lo ∧ hi ≤ b.1 ∧ a.1 < b.1) with
  | some (a, b) =>
    let k := (b.2 - a.2) / (b.1 - a.1)
    (a.2 - k * a.1, k)
  | none => (0, 0)

/-- Sorted numbers, each once. -/
def distinct (l : List Rat) : List Rat :=
  (l.mergeSort fun a b => decide (a ≤ b)).eraseDups

/-- A bound that must be given. -/
def needBound (what : String) (x : Option RatLit) : Except String Rat := do
  match x with
  | none => refuse what "give max"
  | some x => do
    checkVector what #[x] 1
    pure x.toRat

/-- A certificate as read, before the forces are followed. -/
structure ReadForces where
  /-- The mechanism and its motion. -/
  V : VerifiedLinkage
  /-- Number of bodies. -/
  B : Nat
  /-- The bodies, the reactions and the loads. -/
  M : Machine V.n B
  /-- The limits. -/
  Ls : List (ForceLimit V.n (3 * B))
  /-- The unit of the speed. -/
  unit : FreqUnit
  /-- Lowest speed. -/
  lo : Rat
  /-- Highest speed. -/
  hi : Rat
  /-- Names of the limits. -/
  names : List String

/-- Read a load: its force or couple, the number of its body, and its table. -/
def readLoad {n : Nat} (pts : List (String × MechPoint n)) (bs : List (ReadBody n)) (i : Nat)
    (l : LinkageLoadLit) : Except String (Wrench n × Nat × Option (List (Rat × Rat))) := do
  let what := s!"loads[{i}]"
  let some j := bs.findIdx? (·.name == l.body) | throw s!"{what}: there is no body \"{l.body}\""
  let some b := bs[j]? | throw what
  let P : MechPoint n ← match l.at with
    | none => pure ⟨b.body.gx, b.body.gy⟩
    | some p => do
      unless b.points.contains p do
        throw s!"{what}: the point \"{p}\" does not belong to the body \"{l.body}\""
      findPoint pts what p
  let w : Wrench n ← match l.force, l.moment with
    | some f, none => do
      let (x, y) ← readPair what f
      pure ⟨P.x, P.y, x, y, 0⟩
    | none, some q => do
      checkVector what #[q] 1
      pure ⟨P.x, P.y, 0, 0, q.toRat⟩
    | _, _ => refuse what "give either force or moment"
  let some t := l.table | return (w, j, none)
  return (w, j, some (← readTable what t))

/-- Read a force limit. `pins` are the pins, `pinCount` the number of their reactions, `slides` the
guides with their bodies, and `count` the number of all reactions: those of the pins come first,
then those of the guides, then the torque. -/
def readForceLimit {n m : Nat} (pts : List (String × MechPoint n)) (bs : List (ReadBody n))
    (pins : List Pin) (pinCount : Nat) (slides : List (Nat × (Rat × Rat) × List String))
    (count : Nat) (_ : Nat) (l : LinkageForceLimitLit) : Except String (ForceLimit n m) := do
  let what := s!"force limit {l.name}"
  let numbers := l.min.toArray ++ l.max.toArray
  checkVector what numbers numbers.size
  let names := bs.map (·.name)
  let body ← match l.body with
    | none => pure none
    | some b => match names.findIdx? (· == b) with
      | some j => pure (some j)
      | none => throw s!"{what}: there is no body \"{b}\""
  let pick := fun (f : Nat → Rat) => fun j : Fin m => f j.val
  let bound := needBound what l.max
  let of := fun (f : Nat → Rat) =>
    (.value (pick f) (l.min.map RatLit.toRat) (l.max.map RatLit.toRat) : ForceLimit n m)
  let q : ForceLimit n m ← match l.type, body, l.point with
    | "pin-force", some b, some p => do
      let here := pins.zipIdx.filter fun (x, _) =>
        x.point == p && (x.on == b || x.by_ == some b)
      if here.isEmpty then throw s!"{what}: there is no pin of this body at \"{p}\""
      let sign := fun (k : Nat) => match here.find? (·.2 == k) with
        | some (x, _) => if x.on = b then (1 : Rat) else -1
        | none => 0
      pure (.size (pick fun j => if j % 2 = 0 ∧ j < pinCount then sign (j / 2) else 0)
        (pick fun j => if j % 2 = 1 ∧ j < pinCount then sign (j / 2) else 0)
        (← bound))
    | "guide-force", some b, none => do
      let some s := slides.findIdx? (·.1 == b) | refuse what "this body does not slide"
      let g := ((slides[s]?).map (·.2.1)).getD (0, 0)
      let at_ := pinCount + 2 * s
      pure (.size (pick fun j => if j = at_ then g.1 else 0)
        (pick fun j => if j = at_ then g.2 else 0) (← bound))
    | "guide-moment", some b, none => do
      let some s := slides.findIdx? (·.1 == b) | refuse what "this body does not slide"
      pure (of fun j => if j = pinCount + 2 * s + 1 then 1 else 0)
    | "torque", none, none => pure (of fun j => if j = count - 1 then 1 else 0)
    | "speed", none, some p => do
      let P ← findPoint pts what p
      pure (.speed P.x P.y (← bound))
    | "acceleration", none, some p => do
      let P ← findPoint pts what p
      pure (.accel P.x P.y (← bound))
    | "turning-speed", some b, none | "turning-acceleration", some b, none => do
      let turn : Option (Turn n) := (bs[b]?).map (·.body.turn)
      match turn with
      | some (.rod dx dy L) =>
        let hi ← bound
        pure (if l.type == "turning-speed" then .spin dx dy L hi else .spinAccel dx dy L hi)
      | _ => refuse what "this body turns with the crank, or not at all"
    | _, _, _ => refuse what "expected pin-force (body, point), guide-force (body), \
        guide-moment (body), torque, speed (point), acceleration (point), turning-speed (body) \
        or turning-acceleration (body)"
  if l.min.isSome && l.type != "torque" && l.type != "guide-moment" then
    refuse what "min has a meaning for torque and guide-moment only"
  unless q.valid do refuse what "give max (not below 0 for a size), min or both"
  return q

/-- Read a raw `linkage-forces` certificate, given its part that describes the mechanism. -/
def readForces (c : LinkageForcesLit) (mech : LinkageLit) (wide : Rat) :
    Except String ReadForces := do
  unless c.kind = "linkage-forces" do
    throw s!"kind: expected \"linkage-forces\", got \"{c.kind}\""
  if mech.points.any (·.tolerance.isSome) || mech.links.any (·.tolerance.isSome) ||
      (mech.guides.getD #[]).any (·.tolerance.isSome) then
    throw "tolerance: forces are computed for the nominal sizes only"
  let V ← verifyLinkage { mech with kind := "linkage" } wide
  unless V.to = V.from_ + 360 do
    throw "turn: forces need a full turn of the crank (to = from + 360)"
  let n := V.n
  let ⟨pts, _, _⟩ ← readPoints n mech.points V.from_
  let lengths := mech.links.toList.map fun l => (l.length.toRat, l.length.toRat)
  let guides := mech.guides.getD #[]
  let bs ← readEach (fun _ => readBody V.S V.links lengths pts mech.points guides) 0 c.bodies.toList
  let names := bs.map (·.name)
  unless decide names.Nodup do throw "bodies: a name is given twice"
  let some crank := bs.findIdx? (·.crank)
    | throw "bodies: one body must be the crank: the fixed centre and the points that turn \
        around it"
  if (bs.filter (·.crank)).length > 1 then
    throw "bodies: the crank is one body: put all its points in it"
  if let some l := mech.links.find? fun l =>
      !bs.any fun b => b.points.contains l.from && b.points.contains l.to then
    throw s!"links: no body has both ends \"{l.from}\" and \"{l.to}\""
  if let some g := guides.find? fun g =>
      (bs.filter fun b => b.guide.isSome && b.points.contains g.point).length != 1 then
    throw s!"guides: one body must slide with the point \"{g.point}\""
  -- The reactions: two for each pin, the push and the couple of each guide, the torque.
  let pins := readPins pts bs
  let zero : MechPoint n := ⟨⟨0, 0, 0, fun _ => 0⟩, ⟨0, 0, 0, fun _ => 0⟩⟩
  let place := fun (p : String) => (pts.lookup p).getD zero
  -- A force along `(u, v)` at a point, and then another one or a couple.
  let two := fun (p : String) (u v u' v' q : Rat) (on : Nat) (by_ : Option Nat) =>
    let P := place p
    ([⟨⟨P.x, P.y, u, v, 0⟩, on, by_⟩, ⟨⟨P.x, P.y, u', v', q⟩, on, by_⟩] : List (Reaction n))
  let pinR := (pins.map fun p => two p.point 1 0 0 1 0 p.on p.by_).flatten
  let slides := bs.zipIdx.filterMap fun (b, i) => b.guide.map fun g => (i, g, b.points)
  let guideR := (slides.map fun (i, g, ps) => two (ps.headD "") g.1 g.2 0 0 1 i none).flatten
  let motor : Reaction n := ⟨⟨zero.x, zero.y, 0, 0, 1⟩, crank, none⟩
  let rs := (pinR ++ guideR ++ [motor]).toArray
  let B := bs.length
  unless rs.size = 3 * B do
    throw s!"the bodies are joined by {rs.size} unknown forces and couples (pins {pinR.length}, \
      guides {guideR.length}, motor 1), and they have {3 * B} equations: a pin or a body is \
      missing, or one too many"
  -- The loads.
  let loads ← readEach (readLoad pts bs) 0 (c.loads.getD #[]).toList
  let cuts := distinct ([0, 360] ++ loads.flatMap fun l => (l.2.2.getD []).map (·.1))
  let sectors : List (Sector n) := (cuts.zip (cuts.drop 1)).map fun (lo, hi) =>
    ⟨lo, hi, loads.map fun (w, j, t) =>
      let k := match t with
        | none => (1, 0)
        | some t => factorOn t lo hi
      ⟨w, j, k.1, k.2⟩⟩
  let (gx, gy) ← match c.gravity with
    | none => pure (0, 0)
    | some g => readPair "gravity" g
  let bodies := (bs.map (·.body)).toArray
  let none' : Body n := ⟨0, 0, zero.x, zero.y, .none⟩
  let M : Machine n B := ⟨fun i => bodies.getD i none',
    fun j => rs.getD j ⟨⟨zero.x, zero.y, 0, 0, 0⟩, 0, none⟩, gx, gy, sectors⟩
  -- The speed.
  let some unit := FreqUnit.ofString? c.unit
    | throw s!"unit: expected \"rad/s\", \"Hz\" or \"rpm\", got \"{c.unit}\""
  let (lo, hi) ← readPair "speed" c.speed
  unless decide (0 < lo ∧ lo ≤ hi) do throw "speed: need 0 < low ≤ high"
  -- The limits.
  let Ls ← readEach (readForceLimit pts bs pins pinR.length slides rs.size) 0 c.forceLimits.toList
  let lnames := c.forceLimits.toList.map (·.name)
  checkNames "forceLimits" lnames
  if Ls.isEmpty then throw "forceLimits: give at least one limit"
  return ⟨V, B, M, Ls, unit, lo, hi, lnames⟩

/-- Half widths of the pieces of the motion: narrow ones follow the joints more closely, which the
accelerations need. The second is tried when the first is not enough. -/
def forceWidths : List Rat := [closeWidth, closeWidth / 4]

/-- Validate a raw `linkage-forces` certificate, given its part that describes the mechanism, with
the motion followed in pieces of half width at most `wide`. Without a proof, the answer is `none`
unless this is the `last` try. -/
def tryLinkageForces (c : LinkageForcesLit) (mech : LinkageLit) (wide : Rat) (last : Bool) :
    Except String (Option VerifiedLinkageForces) := do
  let ⟨V, B, M, Ls, unit, lo, hi, names⟩ ← readForces c mech wide
  let ω₀ := bandDown (unit.factorLo * lo)
  let ω₁ := bandUp (unit.factorHi * hi)
  let ps := indexed V.k V.p V.qs
  if h : V.to = V.from_ + 360 ∧ (V.from_ < 360 ∧ 0 < lo ∧ lo ≤ hi) ∧
      (0 ≤ ω₀ ∧ ω₀ ≤ unit.factorLo * lo ∧ unit.factorHi * hi ≤ ω₁ ∧ 0 < ω₁) ∧
      (0 < B ∧ Ls ≠ []) ∧ (∀ i, bodyOk V.S (M.bodies i) = true) ∧
      sectorsOk 0 M.sectors = true ∧ ∀ l ∈ Ls, l.valid = true then
    match forceSearchAll V.S M Ls ω₀ ω₁ ps with
    | .ok s =>
      return some ⟨V, B, M, Ls, unit, lo, hi, ω₀, ω₁, h.1, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, s.2, names, s.1⟩
    | .error (.over i v φ) =>
      let (w, ψ) := match Ls[i]? with
        | some l => worst V.S M l ω₀ ω₁ ps
        | none => (v, φ)
      let side := fun (word : String) (x : Option RatLit) => match x with
        | some x => [word ++ " " ++ showShort x.toRat]
        | none => []
      let limits := (c.forceLimits[i]?).map fun l =>
        ", ".intercalate (side "at least" l.min ++ side "at most" l.max)
      throw s!"force limit {names.getD i ""} is broken: it reaches {showF w} at the crank angle \
        {showF ψ}° ({limits.getD ""})"
    | .error (.stuck i v φ) =>
      unless last do return none
      throw (notProved s!"no proof was found near the crank angle {showF φ}°: force limit \
        {names.getD i ""}, with {showF v} there, is nearly reached, or the forces are not decided \
        by the equations")
  else throw "the check failed (a body with impossible values, or loads that do not fill the turn)"

/-- Validate a raw `linkage-forces` certificate, given its part that describes the mechanism. -/
def verifyLinkageForces (c : LinkageForcesLit) (mech : LinkageLit) :
    Except String VerifiedLinkageForces :=
  go forceWidths
where
  /-- Try each width in turn. -/
  go : List Rat → Except String VerifiedLinkageForces
    | [] => throw "no width to try"
    | w :: ws => do
      match ← tryLinkageForces c mech w ws.isEmpty with
      | some V => return V
      | none => go ws

/-- `verifyLinkageForces` of a certificate's JSON value. -/
def verifyLinkageForcesOfJson (j : Json) : Except String VerifiedLinkageForces := do
  let c ← fromJson? (α := LinkageForcesLit) j
  let mech ← fromJson? (α := LinkageLit) j
  verifyLinkageForces c mech

/-- Parse a JSON string and `verifyLinkageForces` it. -/
def verifyLinkageForcesJson (s : String) : Except String VerifiedLinkageForces := do
  let j ← Json.parse s
  verifyLinkageForcesOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalLinkageForce

open Englib.Run Englib.Cert

/-- Checks `linkage-forces` certificates. -/
def checkLinkageForces : KindCheck := .json fun j => do
  let V ← verifyLinkageForcesOfJson j
  let seen := (V.names.zip V.seen).map fun (s, r) => s!"{s} {showF r.1} at {showF r.2.2}°"
  let speed := if V.lo = V.hi then s!"at {showShort V.lo} {V.unit.name}" else
    s!"at every speed from {showShort V.lo} to {showShort V.hi} {V.unit.name}"
  pure ("forces-within-limits",
    s!"  (at every angle of the crank, {speed}, the forces in the pins and guides and the torque \
      exist, are unique and keep every limit; nearest to its limit seen: \
      {", ".intercalate seen}); ",
    ["masses, centres, moments of inertia, loads and lengths are those of the real mechanism",
      "rigid bodies in one plane, pins without friction and play",
      "the crank turns at a constant speed: the torque is the one that keeps it"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "linkage-forces", check := checkLinkageForces }]

end Englib.Cert.Kinds.MechanicalLinkageForce

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs
public import Englib.Core.Poly.Track.Defs
public import Englib.Mechanical.Linkage.Defs

/-!
# Forces in a planar linkage: definitions

The definitions of `Englib.Mechanical.Linkage.Force` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Linkage

variable {n : Nat}

/-! ### Bodies, reactions and loads -/

/-- How a body turns. -/
inductive Turn (n : Nat) where
  /-- It does not turn (a piston). -/
  | none
  /-- With the crank. -/
  | crank
  /-- With the vector `(dx, dy)` between two of its points, of constant length `L`. -/
  | rod (dx dy : Form n) (L : Rat)

/-- A rigid body. -/
structure Body (n : Nat) where
  /-- Mass. -/
  m : Rat
  /-- Moment of inertia about its centre of mass. -/
  I : Rat
  /-- Abscissa of its centre of mass. -/
  gx : Form n
  /-- Ordinate of its centre of mass. -/
  gy : Form n
  /-- How it turns. -/
  turn : Turn n

/-- A force of direction `(dx, dy)` at the point `(x, y)`, with a couple. -/
structure Wrench (n : Nat) where
  /-- Abscissa of the point. -/
  x : Form n
  /-- Ordinate of the point. -/
  y : Form n
  /-- Horizontal part. -/
  dx : Rat
  /-- Vertical part. -/
  dy : Rat
  /-- Couple. -/
  q : Rat

/-- An unknown reaction: a multiple of a wrench on the body number `on`, and the opposite on the
body number `by_` (on the frame when there is none). -/
structure Reaction (n : Nat) where
  /-- The wrench for the value 1. -/
  w : Wrench n
  /-- The body on which it acts. -/
  on : Nat
  /-- The body that receives the opposite. -/
  by_ : Option Nat

/-- A known load: a wrench on a body, times `k₀ + k₁ φ`, with `φ` the angle of the crank in degrees,
from 0 to 360. -/
structure Load (n : Nat) where
  /-- The wrench for the value 1. -/
  w : Wrench n
  /-- The body on which it acts. -/
  on : Nat
  /-- Constant part of the value. -/
  k₀ : Rat
  /-- Change of the value per degree. -/
  k₁ : Rat

/-- The loads while the crank is between two angles (degrees, from 0 to 360). -/
structure Sector (n : Nat) where
  /-- First angle. -/
  lo : Rat
  /-- Last angle. -/
  hi : Rat
  /-- The loads. -/
  loads : List (Load n)

/-- A mechanism with bodies, unknown reactions (three for each body) and loads. -/
structure Machine (n B : Nat) where
  /-- The bodies. -/
  bodies : Fin B → Body n
  /-- The reactions. -/
  reactions : Fin (3 * B) → Reaction n
  /-- Horizontal part of the acceleration of gravity. -/
  gx : Rat
  /-- Vertical part of the acceleration of gravity. -/
  gy : Rat
  /-- The loads, by the angle of the crank. -/
  sectors : List (Sector n)

/-- A limit on forces, velocities or accelerations. -/
inductive ForceLimit (n m : Nat) where
  /-- The size of a force `(Σ cxⱼ uⱼ, Σ cyⱼ uⱼ)` made of reactions. -/
  | size (cx cy : Fin m → Rat) (hi : Rat)
  /-- One reaction, or a sum of reactions with factors. -/
  | value (c : Fin m → Rat) (lo hi : Option Rat)
  /-- The speed of a point. -/
  | speed (x y : Form n) (hi : Rat)
  /-- The size of the acceleration of a point. -/
  | accel (x y : Form n) (hi : Rat)
  /-- The size of the angular velocity of a body, given by a vector of constant length `L` in it. -/
  | spin (dx dy : Form n) (L hi : Rat)
  /-- The size of the angular acceleration of such a body. -/
  | spinAccel (dx dy : Form n) (L hi : Rat)

/-! ### Following the motion -/

open Track

/-- The change of a coordinate (`Form.lin`), followed by a track. -/
def Form.linT (f : Form n) (c s : Track) (x : Vector Track n) : Track :=
  (((ofRat f.b).mul c).add ((ofRat f.d).mul s)).add (Track.sum fun i : Fin n =>
    (ofRat (f.e i)).mul x[i])

/-- A coordinate, followed by a track. -/
def Form.evalT (f : Form n) (c s : Track) (x : Vector Track n) : Track :=
  (ofRat f.a).add (f.linT c s x)

/-- The state of the mechanism over a part of a piece: `cos θ`, `sin θ`, the joints, their
velocities and accelerations (per radian of the crank), and the angle in degrees. -/
structure State (n : Nat) where
  /-- `cos θ`. -/
  c : Track
  /-- `sin θ`. -/
  s : Track
  /-- Joints. -/
  x : Vector Track n
  /-- Velocities of the joints. -/
  v : Vector Track n
  /-- Accelerations of the joints. -/
  a : Vector Track n
  /-- Angle of the crank in degrees. -/
  φ : Track

namespace State

variable (t : State n)

/-- A coordinate. -/
def pos (f : Form n) : Track := f.evalT t.c t.s t.x

/-- Its velocity per radian of the crank. -/
def vel (f : Form n) : Track := f.linT (t.s.times (-1)) t.c t.v

/-- Its acceleration per radian squared of the crank. -/
def acc (f : Form n) : Track := f.linT (t.c.times (-1)) (t.s.times (-1)) t.a

end State

/-- The slope of a quantity (`Measure.slope`). -/
def Measure.slopeT (t : State n) (j : Fin n) : Measure n → Track
  | .lin f => ofRat (f.e j)
  | .dot X₁ Y₁ X₂ Y₂ =>
    (((ofRat (X₁.e j)).mul (t.pos X₂)).add ((ofRat (X₂.e j)).mul (t.pos X₁))).add
      (((ofRat (Y₁.e j)).mul (t.pos Y₂)).add ((ofRat (Y₂.e j)).mul (t.pos Y₁)))

/-- The first derivative of a quantity (`Measure.d1`). -/
def Measure.d1T (t : State n) : Measure n → Track
  | .lin f => t.vel f
  | .dot X₁ Y₁ X₂ Y₂ =>
    (((t.vel X₁).mul (t.pos X₂)).add ((t.pos X₁).mul (t.vel X₂))).add
      (((t.vel Y₁).mul (t.pos Y₂)).add ((t.pos Y₁).mul (t.vel Y₂)))

/-- The second derivative of a quantity (`Measure.d2`). -/
def Measure.d2T (t : State n) : Measure n → Track
  | .lin f => t.acc f
  | .dot X₁ Y₁ X₂ Y₂ =>
    ((((t.acc X₁).mul (t.pos X₂)).add (((t.vel X₁).mul (t.vel X₂)).times 2)).add
      ((t.pos X₁).mul (t.acc X₂))).add
    ((((t.acc Y₁).mul (t.pos Y₂)).add (((t.vel Y₁).mul (t.vel Y₂)).times 2)).add
      ((t.pos Y₁).mul (t.acc Y₂)))

/-- No velocities. -/
def zeros : Vector Track n := Vector.ofFn fun _ => zero

/-- A polynomial in `δ` as one in `δ − d`. -/
def shiftP (d : Rat) : Poly1 → Poly1
  | [] => []
  | a :: p => addP [a] (mulP [d, 1] (shiftP d p))

/-- `∫₀ p`. -/
def integral (p : Poly1) : Poly1 := 0 :: go 1 p
where
  /-- The coefficients from the power `k` on. -/
  go (k : Nat) : Poly1 → Poly1
    | [] => []
    | a :: p => a / k :: go (k + 1) p

/-- At or below `360 / π`, and used as its value. -/
def turnDegrees : Rat := 360 / TrigBounds.piHi

/-- At or above the error of `turnDegrees`. -/
def turnDegreesError : Rat := 360 / TrigBounds.piLo - 360 / TrigBounds.piHi

/-- The angle of the crank at the middle of a piece, in degrees, from the middle of its half-turn:
between these two numbers. -/
def Piece.middleAngle (p : Piece n) : Rat × Rat :=
  let lo := TrigBounds.atanLoQ p.t₀
  let hi := TrigBounds.atanHiQ p.t₀
  (min (lo * turnDegrees) (lo * (turnDegrees + turnDegreesError)),
    max (hi * turnDegrees) (hi * (turnDegrees + turnDegreesError)))

/-- Near the angle of the crank in degrees, from the middle of the half-turn. -/
def Piece.angleP (p : Piece n) : Poly1 :=
  addP [p.middleAngle.1] (smulP turnDegrees (integral p.u))

/-- The error of `angleP`. -/
def Piece.angleError (p : Piece n) : Rat :=
  (p.middleAngle.2 - p.middleAngle.1) +
    p.h * ((turnDegrees + turnDegreesError) * p.turnError + turnDegreesError * bnd p.h p.u)

/-- What the search gives for a part of a piece, not trusted: approximate velocities, accelerations
and reactions, with the inverses of their equations. -/
structure ForceGuess (n m : Nat) where
  /-- Velocities. -/
  v : Guess n
  /-- Accelerations. -/
  a : Guess n
  /-- Reactions, for each case (a sector of the loads and a speed). -/
  u : List (Guess m)

/-- The state over the part `|δ − d| ≤ h` of a piece in the half-turn `k`, for joints in the tube of
size `r`, before velocities and accelerations are known. -/
def stateStart (p : Piece n) (r : Rat) (k : Nat) (d h : Rat) : State n :=
  let x : Vector Track n := Vector.ofFn fun i : Fin n => ofPoly h (shiftP d (p.x i)) (r * p.w i)
  ⟨ofPoly h (shiftP d p.cosP) p.turnError, ofPoly h (shiftP d p.sinP) p.turnError, x, zeros, zeros,
    (ofRat (180 * k)).add (ofPoly h (shiftP d p.angleP) p.angleError)⟩

/-- The slopes of the loop equations, each computed once. -/
def slopesT (S : System n) (t : State n) : Vector (Vector Track n) n :=
  Vector.ofFn fun k => Vector.ofFn fun j => (S.m k).slopeT t j

/-- The same state with velocities and accelerations (`none` when a guess is not good enough). -/
def stateOf (S : System n) (p : Piece n) (r : Rat) (k : Nat) (d h : Rat) (gv ga : Guess n) :
    Option (State n) :=
  let t₀ := stateStart p r k d h
  let J := slopesT S t₀
  match gv.solve (fun k j => J[k][j]) (fun k => ((S.m k).d1T t₀).times (-1)) with
  | none => none
  | some v =>
    let t₁ : State n := { t₀ with v := v }
    match ga.solve (fun k j => J[k][j]) (fun k => ((S.m k).d2T t₁).times (-1)) with
    | none => none
    | some a => some { t₁ with a := a }

variable {B : Nat}

/-- The body of an equation. -/
def bodyOf (k : Fin (3 * B)) : Fin B := ⟨k.val / 3, Nat.div_lt_of_lt_mul k.isLt⟩

/-- A wrench on the body with centre `(gx, gy)`: its force (`axis` 0 and 1) and its moment about the
centre (`axis` 2). -/
def Wrench.part (w : Wrench n) (t : State n) (b : Body n) (axis : Nat) : Track :=
  match axis with
  | 0 => ofRat w.dx
  | 1 => ofRat w.dy
  | _ => (((ofRat w.dy).mul ((t.pos w.x).sub (t.pos b.gx))).sub
      ((ofRat w.dx).mul ((t.pos w.y).sub (t.pos b.gy)))).add (ofRat w.q)

/-- The part of a reaction in an equation. -/
def Machine.entry (M : Machine n B) (t : State n) (k j : Fin (3 * B)) : Track :=
  let r := M.reactions j
  let i := bodyOf k
  if r.on = i.val then r.w.part t (M.bodies i) (k.val % 3)
  else if r.by_ = some i.val then (r.w.part t (M.bodies i) (k.val % 3)).times (-1)
  else zero

/-- The angular acceleration of a body, per radian squared of the crank. -/
def Turn.accT (t : State n) : Turn n → Track
  | .none => zero
  | .crank => zero
  | .rod dx dy L => (ofRat (1 / (L * L))).mul
      (((t.pos dx).mul (t.acc dy)).sub ((t.pos dy).mul (t.acc dx)))

/-- The value of a load, with the angle `φ` in degrees. -/
def Load.valueT (l : Load n) (φ : Track) : Track := (ofRat l.k₀).add ((ofRat l.k₁).mul φ)

/-- The loads of a sector in an equation. -/
def Machine.loadT (M : Machine n B) (t : State n) (φ : Track) (ls : List (Load n))
    (k : Fin (3 * B)) : Track :=
  let i := bodyOf k
  ls.foldr (fun l acc => if l.on = i.val then
    ((l.valueT φ).mul (l.w.part t (M.bodies i) (k.val % 3))).add acc else acc) zero

/-- Mass times acceleration, less the loads and the weight, for the square `ω²` of the speed. -/
def Machine.rhsT (M : Machine n B) (t : State n) (φ : Track) (ls : List (Load n)) (ω₂ : Rat)
    (k : Fin (3 * B)) : Track :=
  let b := M.bodies (bodyOf k)
  let inertia := match k.val % 3 with
    | 0 => ((ofRat (b.m * ω₂)).mul (t.acc b.gx)).sub (ofRat (b.m * M.gx))
    | 1 => ((ofRat (b.m * ω₂)).mul (t.acc b.gy)).sub (ofRat (b.m * M.gy))
    | _ => (ofRat (b.I * ω₂)).mul (b.turn.accT t)
  inertia.sub (M.loadT t φ ls k)

/-- A sum of reactions with factors. -/
def combineT {m : Nat} (c : Fin m → Rat) (u : Vector Track m) : Track :=
  Track.sum fun j : Fin m => (ofRat (c j)).mul u[j]

/-- The square of the size of a vector. -/
def square (x y : Track) : Track := (x.mul x).add (y.mul y)

/-- A limit that can be asked: a size not below 0, and a vector with a length. -/
def ForceLimit.valid {m : Nat} : ForceLimit n m → Bool
  | .size _ _ hi => decide (0 ≤ hi)
  | .value _ lo hi => lo.isSome || hi.isSome
  | .speed _ _ hi => decide (0 ≤ hi)
  | .accel _ _ hi => decide (0 ≤ hi)
  | .spin _ _ L hi => decide (0 < L ∧ 0 ≤ hi)
  | .spinAccel _ _ L hi => decide (0 < L ∧ 0 ≤ hi)

/-- A limit on reactions holds. -/
def ForceLimit.forceOk {m : Nat} (u : Vector Track m) : ForceLimit n m → Bool
  | .size cx cy hi => (square (combineT cx u) (combineT cy u)).below (hi * hi)
  | .value c lo hi =>
    (match lo with
      | some lo => (combineT c u).above lo
      | none => true) &&
    (match hi with
      | some hi => (combineT c u).below hi
      | none => true)
  | _ => true

/-- A limit on velocities or accelerations holds, for the greatest speed `ω` of the crank. -/
def ForceLimit.motionOk {m : Nat} (t : State n) (ω : Rat) : ForceLimit n m → Bool
  | .speed x y hi => (square (t.vel x) (t.vel y)).below (hi * hi / (ω * ω))
  | .accel x y hi => (square (t.acc x) (t.acc y)).below (hi * hi / (ω * ω * (ω * ω)))
  | .spin dx dy L hi =>
    let z := ((t.pos dx).mul (t.vel dy)).sub ((t.pos dy).mul (t.vel dx))
    z.below (hi * (L * L) / ω) && z.above (-(hi * (L * L) / ω))
  | .spinAccel dx dy L hi =>
    let z := ((t.pos dx).mul (t.acc dy)).sub ((t.pos dy).mul (t.acc dx))
    z.below (hi * (L * L) / (ω * ω)) && z.above (-(hi * (L * L) / (ω * ω)))
  | _ => true

/-- A case: the loads of a sector, seen `z` turns later, and the square of a speed. -/
structure Case (n : Nat) where
  /-- The sector. -/
  sector : Sector n
  /-- Whole turns. -/
  z : Int
  /-- The square of the speed. -/
  ω₂ : Rat

/-- Degrees by which a sector must be missed to be left out. -/
def sectorMargin : Rat := 1 / 10 ^ 9

/-- The angle `φ` surely lies outside the sector, seen `z` turns later. -/
def outside (φ : Track) (σ : Sector n) (z : Int) : Bool :=
  φ.above (σ.hi + 360 * z + sectorMargin) || φ.below (σ.lo + 360 * z - sectorMargin)

/-- The cases to check: every sector that the crank may be in, for both ends of the speeds. -/
def casesOf (M : Machine n B) (φ : Track) (ω₀ ω₁ : Rat) : List (Case n) :=
  M.sectors.flatMap fun σ => [-1, 0, 1].flatMap fun z =>
    if outside φ σ z then [] else
      ⟨σ, z, ω₀ * ω₀⟩ :: if ω₀ = ω₁ then [] else [⟨σ, z, ω₁ * ω₁⟩]

/-- Every case has its reactions, within the limits. -/
def casesOk (M : Machine n B) (t : State n) (A : Fin (3 * B) → Fin (3 * B) → Track)
    (Ls : List (ForceLimit n (3 * B))) : List (Case n) → List (Guess (3 * B)) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, g :: gs =>
    (match g.solve A (M.rhsT t (t.φ.sub (ofRat (360 * q.z))) q.sector.loads q.ω₂) with
      | some u => Ls.all (·.forceOk u)
      | none => false) && casesOk M t A Ls qs gs

/-- The check of the part `|δ − d| ≤ h` of a piece. -/
def forceLeafOk (S : System n) (M : Machine n B) (Ls : List (ForceLimit n (3 * B))) (ω₀ ω₁ : Rat)
    (p : Piece n) (r : Rat) (k : Nat) (d h : Rat) (g : ForceGuess n (3 * B)) : Bool :=
  decide (0 < h) && decide (d.abs + h ≤ p.h) &&
  match stateOf S p r k d h g.v g.a with
  | none => false
  | some t =>
    let E : Vector (Vector Track (3 * B)) (3 * B) := Vector.ofFn fun k => Vector.ofFn fun j =>
      M.entry t k j
    Ls.all (·.motionOk t ω₁) && casesOk M t (fun k j => E[k][j]) Ls (casesOf M t.φ ω₀ ω₁) g.u

/-- The range `[lo, hi]` of `δ` in a piece is cut into parts that all pass. -/
inductive ForceCovered (S : System n) (M : Machine n B) (Ls : List (ForceLimit n (3 * B)))
    (ω₀ ω₁ : Rat) (p : Piece n) (r : Rat) (k : Nat) : (lo hi : Rat) → Prop
  /-- One part that passes. -/
  | leaf (lo hi : Rat) (g : ForceGuess n (3 * B))
      (h : forceLeafOk S M Ls ω₀ ω₁ p r k ((lo + hi) / 2) ((hi - lo) / 2) g = true) :
      ForceCovered S M Ls ω₀ ω₁ p r k lo hi
  /-- The range cut at `m`. -/
  | cut (lo hi m : Rat) (h₁ : ForceCovered S M Ls ω₀ ω₁ p r k lo m)
      (h₂ : ForceCovered S M Ls ω₀ ω₁ p r k m hi) : ForceCovered S M Ls ω₀ ω₁ p r k lo hi

/-- The pieces of a chain with the number of the half-turn of each. -/
def indexed (k : Nat) : Piece n → List (Piece n) → List (Nat × Piece n)
  | p, [] => [(k, p)]
  | p, q :: qs => (k, p) :: indexed (k + if p.odd = q.odd then 0 else 1) q qs

end Linkage

end Englib

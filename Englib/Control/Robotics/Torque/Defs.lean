/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Inertia.Defs
public import Englib.Control.Robotics.Speed.Defs

/-!
# The torques that a motion needs: definitions

What the checker runs; the theorems are in `Englib.Control.Robotics.Torque`.

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

namespace Englib

namespace Robot

/-! ### A link as some masses at points -/

/-- A rational number near the square root of `q`, and positive. -/
def nearRoot (q : Rat) : Rat := (rootUp (q * ((4 ^ trigBits : Nat) : Rat)).floor : Rat) / 2 ^ trigBits

/-- Two equal masses on both sides of `c` along `v`, that add `d v vᵀ` to the second moments; they
are near the distance at which each pair has a third of the mass `m`. -/
def pairMass (m : Rat) (c : V3 Rat) (d : Rat) (v : V3 Rat) : List (Rat × V3 Rat) :=
  let s := nearRoot (3 * d / m)
  [(d / (2 * s ^ 2), ⟨c.x + s * v.x, c.y + s * v.y, c.z + s * v.z⟩),
    (d / (2 * s ^ 2), ⟨c.x - s * v.x, c.y - s * v.y, c.z - s * v.z⟩)]

/-- The second moments as a sum of `d v vᵀ`, by elimination. -/
def Sym3.squares (S : Sym3) : List (Rat × V3 Rat) :=
  let a := if S.xx = 0 then (0, 0) else (S.xy / S.xx, S.xz / S.xx)
  let yy := S.yy - a.1 * S.xy
  let yz := S.yz - a.1 * S.xz
  let b := if yy = 0 then 0 else yz / yy
  [(S.xx, ⟨1, a.1, a.2⟩), (yy, ⟨0, 1, b⟩), (S.zz - a.2 * S.xz - b * yz, ⟨0, 0, 1⟩)]

/-- Masses at points with the mass, the centre and the inertia of a link: three pairs, and at the
centre what is left. -/
def linkMasses (m : Rat) (c : V3 Rat) (I : Sym3) : List (Rat × V3 Rat) :=
  let l := I.spread.squares.flatMap fun e => pairMass m c e.1 e.2
  (m - (l.map (·.1)).sum, c) :: l

/-! ### Accelerations -/

/-- One change of frame for a point, its velocity and its acceleration. `w` and `u` are the speeds
and the accelerations of the joints. -/
def Step.applyRate2 (q : Nat → Reading) (w u : Nat → Rate) (m : Step)
    (s : (Spot × Spot) × Spot) : (Spot × Spot) × Spot :=
  let pv := m.applyRate q w s.1
  (pv, match m with
    | .shift _ => s.2
    | .turn a r => s.2.turn a r
    | .hinge a j =>
      (((s.2.turn a (q j)).spin a (w j) (s.1.2.turn a (q j))).spin a (u j) pv.1).spin a (w j) pv.2
    | .slide a j => s.2.slide a (u j).along)

/-- The speed of every joint over a part, in a piece that takes the time `T`. -/
def Part.ratesIn (T : Rat) (t : Part) : Array Rate :=
  (t.joints.map fun p => let r := around t.m t.h (diffP p); readRate (r.1 / T) (r.2 / T)).toArray

/-- The acceleration of every joint over a part, in a piece that takes the time `T`. -/
def Part.rates2 (T : Rat) (t : Part) : Array Rate :=
  (t.joints.map fun p =>
    let r := around t.m t.h (diffP (diffP p))
    readRate (r.1 / (T * T)) (r.2 / (T * T))).toArray

/-- The speeds when only joint `j` moves, with speed 1. -/
def only (j : Nat) : Nat → Rate := fun i => if i = j then ⟨2 ^ trigBits, 0⟩ else ⟨0, 0⟩

/-- Where a point starts: its place on the grid, at rest. -/
def rest : Spot := ⟨⟨0, 0, 0⟩, 0⟩

/-- The acceleration of a point, minus that of gravity (`g`, on the grid). -/
def Carried.pull (q : Nat → Reading) (w u : Nat → Rate) (g : V3 Int) (c : Carried) : Spot :=
  let a := (c.steps.foldr (fun m s => m.applyRate2 q w u s) ((⟨c.point, 2⟩, rest), rest)).2
  ⟨⟨a.p.x - g.x, a.p.y - g.y, a.p.z - g.z⟩, a.e + 2⟩

/-- How a point moves with joint `j` alone: the lever of this joint. -/
def Carried.lever (q : Nat → Reading) (j : Nat) (c : Carried) : Spot :=
  (c.steps.foldr (fun m s => m.applyRate q (only j) s) (⟨c.point, 2⟩, rest)).2

/-- Whether joint `j` moves what comes after this change of frame. -/
def Step.uses (j : Nat) : Step → Bool
  | .hinge _ i => i == j
  | .slide _ i => i == j
  | _ => false

/-- The error of a scalar product of two spots. -/
def dotCost (a b : Spot) : Int :=
  rootUp (dot a.p a.p) * b.e + rootUp (dot b.p b.p) * a.e + a.e * b.e

/-- A bound of the size of the torque of joint `j`, in `1 / grid ^ 2`: the sum over the masses of
mass times (acceleration minus gravity) times lever. `pulls` are the masses with `Carried.pull`. -/
def torqueBound (q : Nat → Reading) (pulls : List (Rat × Carried × Spot)) (j : Nat) : Rat :=
  let s := pulls.foldr (fun e s =>
    if !e.2.1.steps.any (Step.uses j) then s else
    let l := e.2.1.lever q j
    (s.1 + e.1 * (dot e.2.2.p l.p : Rat), s.2 + e.1.abs * (dotCost e.2.2 l : Rat)))
    ((0, 0) : Rat × Rat)
  s.1.abs + s.2

/-- The masses with `Carried.pull` over a part, in a piece that takes the time `T`. -/
def Part.pulls (masses : List (Rat × Carried)) (gravity : V3 Rat) (T : Rat) (t : Part) :
    List (Rat × Carried × Spot) :=
  let q := t.readings
  let w := t.ratesIn T
  let u := t.rates2 T
  let g := onGrid gravity
  masses.map fun c => (c.1, c.2, c.2.pull (fun j => q.getD j still)
    (fun j => w.getD j stillRate) (fun j => u.getD j stillRate) g)

/-- Whether the torque of every joint is within its limit over a part, in a piece that takes the
time `T`. -/
def Part.strong (masses : List (Rat × Carried)) (gravity : V3 Rat) (limits : List Rat) (T : Rat)
    (t : Part) : Bool :=
  let q := t.readings
  let pulls := t.pulls masses gravity T
  limits.zipIdx.all fun e =>
    decide (torqueBound (fun j => q.getD j still) pulls e.2 ≤ e.1 * (grid * grid))

end Robot

end Englib

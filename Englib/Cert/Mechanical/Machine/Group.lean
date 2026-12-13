/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Machine.Group

/-!
# Joint group certificates (JSON)

A `joint-group` certificate claims that the stresses of a group of bolts or weld pieces balance its
load and are allowed.

```json
{ "kind": "joint-group", "pieces": [{"area": {}, "x": {}, "y": {}}], "fx": {},
  "fy": {},
  "moment": {}, "allowed": {} }
```

## Main definitions

* `Cert.JointGroupLit`, `Cert.VerifiedJointGroup`, `Cert.verifyJointGroupJson`.

## Main statements

* `Cert.VerifiedJointGroup.balanced`: what is proved.

## Implementation notes

Elastic, in the plane of the joint. **No standard is checked.**

## Tags

certificate, JSON, bolt group
-/

@[expose] public section

open Lean Finset

namespace Englib.Cert

/-- A piece (raw). -/
structure PieceLit where
  /-- Area. -/
  area : RatLit
  /-- Position. -/
  x : RatLit
  /-- Position. -/
  y : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure JointGroupLit where
  /-- Must be `"joint-group"`. -/
  kind : String
  /-- Bolts or pieces of weld. -/
  pieces : Array PieceLit
  /-- Force. -/
  fx : RatLit
  /-- Force. -/
  fy : RatLit
  /-- Moment. -/
  moment : RatLit
  /-- Allowed stress. -/
  allowed : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified joint-group certificate. -/
structure VerifiedJointGroup where
  /-- Number of pieces. -/
  n : ℕ
  /-- The joint. -/
  data : Group.Joint n ℚ
  /-- Allowed stress. -/
  allowed : ℚ
  /-- **Proof** of the check. -/
  ok : data.Check allowed

/-- **The stresses balance the load and are allowed.** -/
theorem VerifiedJointGroup.balanced (V : VerifiedJointGroup) :
    ∑ i, V.data.area i * V.data.sx i = V.data.fx ∧
      ∑ i, V.data.area i * V.data.sy i = V.data.fy ∧
      ∑ i, V.data.area i * (V.data.x i * V.data.sy i - V.data.y i * V.data.sx i) = V.data.m ∧
      ∀ i, V.data.sx i ^ 2 + V.data.sy i ^ 2 ≤ V.allowed ^ 2 := Group.Joint.ok V.ok

/-- Validate a raw `joint-group` certificate. -/
def verifyJointGroup (c : JointGroupLit) : Except String VerifiedJointGroup := do
  unless c.kind = "joint-group" do throw s!"kind: expected \"joint-group\", got \"{c.kind}\""
  checkVector "data" #[c.fx, c.fy, c.moment, c.allowed] 4
  for p in c.pieces, i in [0:c.pieces.size] do
    checkVector s!"pieces[{i}]" #[p.area, p.x, p.y] 3
  let p : Group.Joint c.pieces.size ℚ := ⟨fun i => c.pieces[i].area.toRat,
    fun i => c.pieces[i].x.toRat, fun i => c.pieces[i].y.toRat, c.fx.toRat, c.fy.toRat,
    c.moment.toRat⟩
  let allowed := c.allowed.toRat
  if h : p.Check allowed then pure ⟨_, p, allowed, h⟩
  else
    unless decide (∀ i, 0 < p.area i) do throw "pieces: an area is not positive"
    unless decide p.Centred do throw "pieces: positions are not measured from the centre"
    if p.polar ≤ 0 then throw "pieces: all at the same place"
    -- the most loaded piece; every stress scales as 1 / area when all areas grow alike
    let sq (i : Fin c.pieces.size) := p.sx i ^ 2 + p.sy i ^ 2
    let some i := (List.finRange c.pieces.size).foldl (fun b i => match b with
        | some j => if sq j < sq i then some i else some j
        | none => some i) none
      | throw "pieces: none given"
    -- a square root rounded up to 3 decimals (for the message only)
    let rootUp (q : ℚ) : ℚ := ((Nat.sqrt (q * 1000000).ceil.toNat + 1 : ℕ) : ℚ) / 1000
    let stress := rootUp (sq i)
    throw s!"piece {i.val} carries the most: its stress is up to about {showShort stress}, above \
      the allowed {showShort allowed}{beyondText stress allowed}. Fix: make every piece at \
      least {showShort (rootUp (sq i / allowed ^ 2))} times larger in area (same layout)"

/-- Parse a JSON string and `verifyJointGroup` it. -/
def verifyJointGroupJson (s : String) : Except String VerifiedJointGroup := do
  let j ← Json.parse s
  let c ← fromJson? (α := JointGroupLit) j
  verifyJointGroup c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalMachineGroup

open Lean Englib.Cert

/-- Checks `joint-group` certificates. -/
def checkJointGroup : KindCheck := .custom fun kind contents report => do
  match verifyJointGroupJson contents with
  | .ok V =>
    let evidence :=
      ["load and allowed stress", "a rigid plate"]
    report true [("kind", kind), ("verdict", "joint-ok"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.n} pieces, stress at most {V.allowed}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "joint-group", check := checkJointGroup }]

end Englib.Cert.Kinds.MechanicalMachineGroup

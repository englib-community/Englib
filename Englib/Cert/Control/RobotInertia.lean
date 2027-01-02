/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.Robotics.Inertia.Defs

/-!
# Mass and inertia of robot links (JSON)

A `robot-inertia` certificate: for each link its `mass`, its `centre` of mass and its `inertia`
matrix about this centre, in the same axes, and if wanted a `box` in these axes that holds the link.

```json
{ "kind": "robot-inertia",
  "links": [ { "name": "forearm", "mass": 2, "centre": [0, 0, "1/5"],
               "inertia": { "xx": "3/100", "yy": "3/100", "zz": "1/200",
                            "xy": 0, "xz": 0, "yz": 0 },
               "box": { "low": ["-1/10", "-1/10", 0], "high": ["1/10", "1/10", "2/5"] } } ] }
```

## Main definitions

* `Cert.RobotInertiaLit`, `Cert.VerifiedRobotInertia`, `Cert.verifyRobotInertiaJson`.

## Main statements

In `Englib.Cert.Control.RobotInertia.Meaning`:

* `Cert.VerifiedRobotInertia.exists_body`: **each link has the mass, the centre and the inertia of
  a body that can exist**.

## Tags

certificate, JSON, robot, inertia, mass, URDF
-/

@[expose] public section

open Englib.Run Englib.Robot

namespace Englib.Cert

/-- An inertia matrix, with the signs of a robot description (URDF): `xy` is `-∑ m x y`. -/
structure RobotLinkInertiaLit where
  /-- Moment about the first axis. -/
  xx : RatLit
  /-- Moment about the second axis. -/
  yy : RatLit
  /-- Moment about the third axis. -/
  zz : RatLit
  /-- Product of inertia. -/
  xy : RatLit
  /-- Product of inertia. -/
  xz : RatLit
  /-- Product of inertia. -/
  yz : RatLit
  deriving FromJson, ToJson

/-- A box. -/
structure RobotLinkBoxLit where
  /-- The least coordinates. -/
  low : Array RatLit
  /-- The greatest coordinates. -/
  high : Array RatLit
  deriving FromJson, ToJson

/-- A link. -/
structure RobotLinkLit where
  /-- Its name. -/
  name : String
  /-- Its mass. -/
  mass : RatLit
  /-- Its centre of mass. -/
  centre : Array RatLit
  /-- Its inertia matrix about the centre of mass. -/
  inertia : RobotLinkInertiaLit
  /-- A box that holds the link. -/
  box : Option RobotLinkBoxLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure RobotInertiaLit where
  /-- Must be `"robot-inertia"`. -/
  kind : String
  /-- The links. -/
  links : Array RobotLinkLit
  deriving FromJson, ToJson

/-- A link with exact numbers. -/
structure RobotLink where
  /-- Its name. -/
  name : String
  /-- Its mass. -/
  mass : Rat
  /-- Its centre of mass. -/
  centre : V3 Rat
  /-- Its inertia matrix about the centre of mass. -/
  inertia : Sym3
  /-- The corners of a box that holds the link. -/
  box : Option (V3 Rat × V3 Rat)

/-- Whether a link passes: its mass is positive, a body can have its inertia, and the mass can lie
within the box along each axis. -/
def RobotLink.ok (l : RobotLink) : Bool :=
  decide (0 < l.mass) && l.inertia.spread.psd &&
    match l.box with
    | none => true
    | some b => inBox l.mass l.centre l.inertia.spread b.1 b.2

/-- Why a link fails. -/
def RobotLink.miss (l : RobotLink) : String :=
  let S := l.inertia.spread
  let what := s!"links: \"{l.name}\": "
  if l.mass ≤ 0 then what ++ "the mass must be positive"
  else if S.xx < 0 then what ++ "no body has this inertia: xx is more than yy + zz"
  else if S.yy < 0 then what ++ "no body has this inertia: yy is more than xx + zz"
  else if S.zz < 0 then what ++ "no body has this inertia: zz is more than xx + yy"
  else if !S.psd then what ++ "no body has this inertia: xy, xz or yz is too large"
  else match l.box with
    | none => what ++ "not proved"
    | some (a, b) =>
      let bad := [("x", l.centre.x, S.xx, a.x, b.x), ("y", l.centre.y, S.yy, a.y, b.y),
        ("z", l.centre.z, S.zz, a.z, b.z)].find? fun (_, c, s, lo, hi) => !inRange l.mass c s lo hi
      match bad with
      | none => what ++ "not proved"
      | some (n, c, _, lo, hi) =>
        if c < lo || hi < c then what ++ s!"the centre of mass is outside the box along {n}"
        else what ++ s!"no body within the box has this inertia: the mass would have to reach \
          outside it along {n}. Is the inertia in the units of the mass and the lengths, and \
          about the centre of mass?"

/-- A verified `robot-inertia` certificate. -/
structure VerifiedRobotInertia where
  /-- The links. -/
  links : List RobotLink
  /-- **Proof**: every link passes. -/
  ok : links.all RobotLink.ok = true

/-- A number of a certificate, with a nonzero denominator. -/
def robotLinkRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- Three coordinates of a link. -/
def robotLinkPoint (what : String) (p : Array RatLit) : Except String (V3 Rat) := do
  unless p.size == 3 do throw s!"{what}: a point needs three coordinates"
  pure ⟨← robotLinkRat what (p.getD 0 default), ← robotLinkRat what (p.getD 1 default),
    ← robotLinkRat what (p.getD 2 default)⟩

/-- A link of a certificate. -/
def robotLink (l : RobotLinkLit) : Except String RobotLink := do
  let what := s!"links: \"{l.name}\""
  let r := robotLinkRat what
  let i := l.inertia
  pure { name := l.name, mass := ← r l.mass, centre := ← robotLinkPoint what l.centre
         inertia := ⟨← r i.xx, ← r i.xy, ← r i.xz, ← r i.yy, ← r i.yz, ← r i.zz⟩
         box := ← l.box.mapM fun b => do
           pure (← robotLinkPoint what b.low, ← robotLinkPoint what b.high) }

/-- Validate a raw `robot-inertia` certificate. -/
def verifyRobotInertia (c : RobotInertiaLit) : Except String VerifiedRobotInertia := do
  unless c.kind = "robot-inertia" do
    throw s!"kind: expected \"robot-inertia\", got \"{c.kind}\""
  if c.links.isEmpty then throw "links: give at least one"
  let links ← c.links.toList.mapM robotLink
  if h : links.all RobotLink.ok = true then pure { links, ok := h }
  else throw (((links.find? fun l => !l.ok).map RobotLink.miss).getD "links: not proved")

/-- `verifyRobotInertia` of a certificate's JSON value. -/
def verifyRobotInertiaOfJson (j : Json) : Except String VerifiedRobotInertia := do
  verifyRobotInertia (← fromJson? (α := RobotInertiaLit) j)

/-- Parse a JSON string and `verifyRobotInertia` it. -/
def verifyRobotInertiaJson (s : String) : Except String VerifiedRobotInertia := do
  let j ← Json.parse s
  verifyRobotInertiaOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlRobotInertia

open Englib.Run Englib.Cert Englib.Robot

/-- Checks `robot-inertia` certificates. -/
def checkRobotInertia : KindCheck := .json fun j => do
  let c ← fromJson? (α := RobotInertiaLit) j
  let V ← verifyRobotInertia c
  let mass := V.links.foldl (fun s l => s + l.mass) 0
  let open_ := V.links.filter (·.box.isNone)
  pure ("inertia-possible",
    s!"  (a real body can have the mass, centre and inertia of each of {V.links.length} links; \
      total mass {showShort mass}; ",
    ["possible values can still be wrong for this link: weigh it, or measure it"] ++
      (if open_.isEmpty then [] else
        [s!"no box given, so the size is not checked: {", ".intercalate (open_.map (·.name))}"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robot-inertia", check := checkRobotInertia }]

end Englib.Cert.Kinds.ControlRobotInertia

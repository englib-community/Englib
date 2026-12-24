/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Strength.ShaftStress.Defs

/-!
# Shaft strength certificates (JSON)

A `shaft-strength` certificate claims that, at every point of every listed section of a round
shaft, the von Mises stress from bending, torsion and axial force is at most the allowed stress
(`Englib.Mechanical.Strength.ShaftStress`):

```json
{ "kind": "shaft-strength", "allowed": {...},
  "sections": [ { "name": "bearing seat", "outer": {...}, "inner": {...},
                  "axial": {...}, "bending": {...}, "torque": {...} } ] }
```

`inner` (`0` for a solid shaft), `axial` and `name` may be left out. Any consistent units: for
example mm, N, N·mm and MPa.

## Main definitions

* `Cert.ShaftStrengthLit`, `Cert.VerifiedShaftStrength`, `Cert.verifyShaftStrengthJson`.

## Main statements

* `Cert.VerifiedShaftStrength.mises_le` (in `Englib.Cert.Mechanical.Strength.ShaftStress.Meaning`):
  at every point of every section, `σ² + 3 τ² ≤ σₐ²`.

## Tags

certificate, JSON, shaft, von Mises
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A section of a shaft (raw). -/
structure ShaftSectionLit where
  /-- A name, for messages. -/
  name : String := ""
  /-- Outer diameter. -/
  outer : RatLit
  /-- Inner diameter (`0` for a solid shaft). -/
  inner : RatLit := ⟨0, 1⟩
  /-- Axial force (positive in tension). -/
  axial : RatLit := ⟨0, 1⟩
  /-- Bending moment. -/
  bending : RatLit
  /-- Torque. -/
  torque : RatLit
  deriving ToJson, Repr, Inhabited

instance : FromJson ShaftSectionLit where
  fromJson? j := do
    pure { name := ← getOpt j "name" "", outer := ← j.getObjValAs? _ "outer",
           inner := ← getOpt j "inner" ⟨0, 1⟩, axial := ← getOpt j "axial" ⟨0, 1⟩,
           bending := ← j.getObjValAs? _ "bending", torque := ← j.getObjValAs? _ "torque" }

/-- Raw (untrusted) shaft strength certificate. -/
structure ShaftStrengthLit where
  /-- `"shaft-strength"`. -/
  kind : String
  /-- The allowed von Mises stress. -/
  allowed : RatLit
  /-- The sections. -/
  sections : Array ShaftSectionLit
  deriving FromJson, ToJson, Repr

/-- The data of a section: outer and inner diameters, axial force, bending moment, torque. -/
abbrev ShaftData := Rat × Rat × Rat × Rat × Rat

/-- A verified shaft strength certificate. -/
structure VerifiedShaftStrength where
  /-- The allowed stress. -/
  allowed : Rat
  /-- The sections. -/
  sections : List ShaftData
  /-- **Proof** that every section passes the test. -/
  ok : ∀ s ∈ sections, ShaftStress.CheckQ ShaftStress.piLo allowed s.1 s.2.1 s.2.2.1 s.2.2.2.1
    s.2.2.2.2
  /-- The largest von Mises stress, in percent of the allowed stress (for the report). -/
  worst : Rat

/-- The von Mises stress at the worst point, over the allowed stress, with `πₗ` for `π`, in
percent, rounded up to 0.1% (for messages only). -/
def shaftPercent (allowed : Rat) (s : ShaftData) : Rat :=
  let (d, di, N, M, T) := s
  let num := ShaftStress.normalNumQ d di N M ^ 2 + 3 * ShaftStress.shearNumQ d T ^ 2
  let den := (ShaftStress.piLo * (d ^ 4 - di ^ 4) * allowed) ^ 2
  if den ≤ 0 then 0 else ((Nat.sqrt (num / den * 10 ^ 6).ceil.toNat + 1 : Nat) : Rat) / 10

/-- The smallest outer diameter (inner diameter and loads unchanged) that passes the test, found
by doubling, then halving the interval 60 times (for messages only; rounded up). -/
def shaftOuterNeeded (allowed : Rat) (s : ShaftData) : Rat := Id.run do
  let (d, di, N, M, T) := s
  let ok (x : Rat) : Bool := decide (ShaftStress.CheckQ ShaftStress.piLo allowed x di N M T)
  let mut hi := max d (di + 1)
  for _ in [0:200] do
    if ok hi then break
    hi := 2 * hi
  let mut lo := di
  for _ in [0:60] do
    let mid := (lo + hi) / 2
    if ok mid then hi := mid else lo := mid
  return hi

/-- Validate a raw shaft strength certificate. -/
def verifyShaftStrength (c : ShaftStrengthLit) : Except String VerifiedShaftStrength := do
  unless c.kind = "shaft-strength" do
    throw s!"kind: expected \"shaft-strength\", got \"{c.kind}\""
  checkVector "allowed" #[c.allowed] 1
  let a := c.allowed.toRat
  unless 0 < a do throw "allowed: the allowed stress must be positive"
  if c.sections.isEmpty then throw "sections: none given"
  let mut data : List ShaftData := []
  for s in c.sections, k in [0:c.sections.size] do
    let label := if s.name = "" then s!"sections[{k}]" else s!"sections[{k}] ({s.name})"
    checkVector label #[s.outer, s.inner, s.axial, s.bending, s.torque] 5
    let d := s.outer.toRat
    let di := s.inner.toRat
    unless 0 ≤ di do throw s!"{label}: the inner diameter is negative"
    unless di < d do
      throw s!"{label}: the outer diameter {showShort d} is not above the inner diameter \
        {showShort di}"
    let x : ShaftData := (d, di, s.axial.toRat, s.bending.toRat, s.torque.toRat)
    unless decide (ShaftStress.CheckQ ShaftStress.piLo a x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2) do
      let need := showDecUp (shaftOuterNeeded a x) 3
      throw s!"{label}: the von Mises stress reaches about {showShort (shaftPercent a x)}% of \
        the allowed {showShort a} at the surface. An outer diameter of {need} (inner diameter \
        and loads unchanged) would pass"
    data := data ++ [x]
  if h : ∀ s ∈ data, ShaftStress.CheckQ ShaftStress.piLo a s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  then
    pure ⟨a, data, h, (data.map (shaftPercent a)).foldl max 0⟩
  else throw "a section fails the test"

/-- `verifyShaftStrength` of a certificate's JSON value. -/
def verifyShaftStrengthOfJson (j : Json) : Except String VerifiedShaftStrength := do
  let c ← fromJson? (α := ShaftStrengthLit) j
  verifyShaftStrength c

/-- Parse a JSON string and `verifyShaftStrength` it. -/
def verifyShaftStrengthJson (s : String) : Except String VerifiedShaftStrength := do
  let j ← Json.parse s
  verifyShaftStrengthOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalStrengthShaftStress

open Englib.Run Englib.Cert

/-- Checks `shaft-strength` certificates. -/
def checkShaftStrength : KindCheck := .json fun j => do
  let V ← verifyShaftStrengthOfJson j
  pure ("within-allowed",
    s!"  (von Mises stress within the allowed {showShort V.allowed} at every point of " ++
      s!"{V.sections.length} sections; the worst reaches about {showShort V.worst}%; ",
    ["the loads at each section (bending moment, torque, axial force)",
      "the allowed stress for the material and the factor chosen",
      "stress concentrations, fatigue and deflection, checked otherwise"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "shaft-strength", check := checkShaftStrength,
    help :=
      "  kind = shaft-strength: the von Mises stress of a round shaft under bending, torsion\n" ++
      "                           and axial force is within the allowed stress everywhere\n" }]

end Englib.Cert.Kinds.MechanicalStrengthShaftStress

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Grade

/-!
# Grade certificates (JSON)

A `grade` certificate claims that a vehicle can climb a grade with the force available at the
wheels.

```json
{ "kind": "grade", "mass": {}, "gravity": {}, "rolling": {}, "grade": {}, "force": {} }
```

Units: kg, m/s², no unit (rolling coefficient), rise over run, N. Small grades only (the model
takes the sine of the angle as the grade).

## Main definitions

* `Cert.GradeLit`, `Cert.VerifiedGrade`, `Cert.verifyGradeJson`.

## Main statements

* `Cert.VerifiedGrade.climbs`: **`s ≤ F / (m g) − f`**.

## Tags

certificate, JSON, grade, traction
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure GradeLit where
  /-- Must be `"grade"`. -/
  kind : String
  /-- Mass (kg). -/
  mass : RatLit
  /-- Gravity (m/s²). -/
  gravity : RatLit
  /-- Rolling coefficient. -/
  rolling : RatLit
  /-- Grade (rise over run). -/
  grade : RatLit
  /-- Force at the wheels (N). -/
  force : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `grade` certificate. -/
structure VerifiedGrade where
  /-- Mass (kg). -/
  m : ℚ
  /-- Gravity (m/s²). -/
  g : ℚ
  /-- Rolling coefficient. -/
  f : ℚ
  /-- Grade (rise over run). -/
  s : ℚ
  /-- Force at the wheels (N). -/
  F : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < m * g ∧ Grade.force m g f s ≤ F

/-- **The grade is at most `F / (m g) − f`.** -/
theorem VerifiedGrade.climbs (V : VerifiedGrade) : V.s ≤ V.F / (V.m * V.g) - V.f :=
  (Grade.climbs_iff V.ok.1).1 V.ok.2

/-- The force needed to climb as a function of mass, rolling coefficient and grade, and those
inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def gradeModel (m g f s : ℚ) : (Array ℚ → ℚ) × Array (String × ℚ) :=
  (fun xs => Grade.force (xs.getD 0 0) g (xs.getD 1 0) (xs.getD 2 0),
    #[("mass", m), ("rolling coefficient", f), ("grade", s)])

/-- Validate a raw `grade` certificate. -/
def verifyGrade (c : GradeLit) : Except String VerifiedGrade := do
  unless c.kind = "grade" do throw s!"kind: expected \"grade\", got \"{c.kind}\""
  checkVector "data" #[c.mass, c.gravity, c.rolling, c.grade, c.force] 5
  let m := c.mass.toRat
  let g := c.gravity.toRat
  let f := c.rolling.toRat
  let s := c.grade.toRat
  let F := c.force.toRat
  if h : 0 < m * g ∧ Grade.force m g f s ≤ F then
    pure ⟨m, g, f, s, F, h⟩
  else
    unless decide (0 < m * g) do throw "mass, gravity: must be positive"
    let (fm, xs) := gradeModel m g f s
    throw s!"climbing needs {showDecUp (Grade.force m g f s) 0} N, but only {showDec F 0} N are \
      available{beyondText (Grade.force m g f s) F}.{adviseFail fm xs F true}"

/-- Parse a JSON string and `verifyGrade` it. -/
def verifyGradeJson (s : String) : Except String VerifiedGrade := do
  let j ← Json.parse s
  let c ← fromJson? (α := GradeLit) j
  verifyGrade c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveGrade

open Englib.Run Englib.Cert

/-- Checks `grade` certificates. -/
def checkGrade : KindCheck := .simple fun contents => do
  let V ← verifyGradeJson contents
  pure ("climbs",
    s!"  (grade {showShort V.s}; \
      {(fun (f, xs) => adviseOk f xs V.F true "force needed") (gradeModel V.m V.g V.f V.s)}; ",
    ["force at the wheels from the powertrain data", "rolling coefficient of the tyres"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "grade", check := checkGrade }]

end Englib.Cert.Kinds.AutomotiveGrade

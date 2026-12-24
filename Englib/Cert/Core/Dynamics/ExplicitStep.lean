/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Dynamics.CentralDifference.Defs

/-!
# Certificates: a stable explicit time step (JSON)

An `explicit-step` certificate claims that a time step is stable for the central difference
scheme `M (uₙ₊₁ − 2 uₙ + uₙ₋₁) + Δt² K uₙ = 0` with lumped masses:

```json
{ "kind": "explicit-step", "step": "1/1000",
  "mass": [m₀, m₁, ...],
  "stiffness": { "rows": [i, ...], "cols": [j, ...], "values": [v, ...] } }
```

`stiffness` lists the upper triangle of the symmetric stiffness matrix (`i ≤ j`); each entry
stands for both `K i j` and `K j i`. The checker adds up the absolute values of each row in one
pass over the entries (`CentralDiff.rowAbs`) and checks `Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ` for every row.

## Main definitions

* `Cert.ExplicitStepLit`, `Cert.VerifiedExplicitStep`, `Cert.verifyExplicitStepJson`.

## Main statements

* `Cert.VerifiedExplicitStep.bound`, `Cert.VerifiedExplicitStep.stable`,
  `Cert.VerifiedExplicitStep.modes` (in `Englib.Cert.Core.Dynamics.ExplicitStep.Meaning`).

## Tags

certificate, JSON, explicit dynamics, central difference, time step, CFL
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.CentralDiff

/-- The upper triangle of a sparse symmetric matrix, as three arrays. -/
structure UpperTripletLit where
  /-- The row of each entry. -/
  rows : Array Nat
  /-- The column of each entry (at least its row). -/
  cols : Array Nat
  /-- The value of each entry. -/
  values : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `explicit-step` certificate. -/
structure ExplicitStepLit where
  /-- Must be `"explicit-step"`. -/
  kind : String
  /-- The time step. -/
  step : RatLit
  /-- The lumped mass of each unknown. -/
  mass : Array RatLit
  /-- The upper triangle of the stiffness matrix. -/
  stiffness : UpperTripletLit
  /-- Name of the model (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `explicit-step` certificate. -/
structure VerifiedExplicitStep where
  /-- The lumped masses. -/
  mass : Array Rat
  /-- The entries of the stiffness. -/
  entries : List Entry
  /-- The time step. -/
  dt : Rat
  /-- **Proof** of the check. -/
  ok : stepOk mass entries dt = true
  /-- The largest step the row bound allows, in floating point (for the report only). -/
  limit : Float

/-- A rational as a floating-point number, for messages only. -/
def explicitFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- A positive float in scientific notation with four significant digits, for messages only. -/
def sciText (x : Float) : String :=
  if x ≤ 0 then "0" else
    let e := (Float.log10 x).floor
    let m := x / Float.pow 10 e
    let t := toString ((m * 1000).round / 1000)
    let t := if t.contains '.' then
        String.ofList (t.toList.reverse.dropWhile (· == '0')).reverse else t
    let t := if t.endsWith "." then String.ofList t.toList.dropLast else t
    s!"{t}e{e.toInt64}"

/-- The largest step the row bound allows, `2 / √(maxᵢ rᵢ / mᵢ)`, in floating point (for the
report only). -/
def explicitStepLimit (m : Array Rat) (r : Array Rat) : Float := Id.run do
  let mut w : Float := 0
  for mi in m, ri in r do
    if 0 < mi then w := max w (explicitFloat ri / explicitFloat mi)
  return if w > 0 then 2 / Float.sqrt w else 0

/-- Validate a raw `explicit-step` certificate. -/
def verifyExplicitStep (c : ExplicitStepLit) : Except String VerifiedExplicitStep := do
  unless c.kind = "explicit-step" do
    throw s!"kind: expected \"explicit-step\", got \"{c.kind}\""
  let n := c.mass.size
  unless 0 < n do throw "mass: at least one unknown"
  let dt := c.step.toRat
  unless decide (0 < dt) do throw s!"step: a positive time step expected, got {showShort dt}"
  let s := c.stiffness
  unless s.rows.size = s.values.size && s.cols.size = s.values.size do
    throw s!"stiffness: rows, cols and values must have the same length \
      ({s.rows.size}, {s.cols.size}, {s.values.size})"
  let m := c.mass.map RatLit.toRat
  for mi in m, i in [0:n] do
    unless decide (0 < mi) do throw s!"mass[{i}]: a positive mass expected, got {showShort mi}"
  let mut E : Array Entry := Array.mkEmpty s.values.size
  for i in s.rows, j in s.cols, v in s.values, k in [0:s.values.size] do
    unless i < n && j < n do throw s!"stiffness entry {k}: ({i}, {j}) is outside the {n} unknowns"
    unless i ≤ j do
      throw s!"stiffness entry {k}: ({i}, {j}) is below the diagonal; give the upper triangle"
    E := E.push (i, j, v.toRat)
  let entries := E.toList
  let r := rowAbs m.size entries
  if hok : stepOkWith m entries dt r = true then
    pure ⟨m, entries, dt, by unfold stepOk; exact hok, explicitStepLimit m r⟩
  else
    let lim := sciText (explicitStepLimit m r)
    for mi in m, ri in r, i in [0:n] do
      unless decide (dt * dt * ri < 4 * mi) do
        throw s!"row {i}: Δt² Σⱼ|Kᵢⱼ| = {showShort (dt * dt * ri)} is not below 4 mᵢ = \
          {showShort (4 * mi)}; the row bound allows steps below about {lim}"
    throw "internal: step"

/-- `verifyExplicitStep` of a certificate's JSON value. -/
def verifyExplicitStepOfJson (j : Json) : Except String VerifiedExplicitStep := do
  let cert ← fromJson? (α := ExplicitStepLit) j
  verifyExplicitStep cert

/-- Parse a JSON string and `verifyExplicitStep` it. -/
def verifyExplicitStepJson (s : String) : Except String VerifiedExplicitStep := do
  let j ← Json.parse s
  verifyExplicitStepOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsExplicitStep

open Englib.Run Englib.Cert Englib.CentralDiff

/-- Checks `explicit-step` certificates. -/
def checkStep : KindCheck := .json fun j => do
  let V ← verifyExplicitStepOfJson j
  let lim := sciText V.limit
  pure ("stable step",
    s!"  ({V.mass.size} unknowns, {V.entries.length} stiffness entries; step {showShort V.dt}, \
      the row bound allows up to about {lim}; ",
    ["the stiffness is positive semidefinite (no part of the model is unstable on its own)",
      "the masses and stiffness are those of the model (damping, contact and plasticity change \
        the limit)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "explicit-step", check := checkStep }]

end Englib.Cert.Kinds.CoreDynamicsExplicitStep

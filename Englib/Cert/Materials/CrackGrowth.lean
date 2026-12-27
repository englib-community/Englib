/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Materials.CrackGrowth.Defs

/-!
# Certificates: a crack that grows under repeated loads (JSON)

A `crack-growth` certificate claims that a crack does not pass a critical size within a number of
cycles, for every value in given ranges, by Paris' law `da/dN = C (Y ΔS √(π a)) ^ m`:

```json
{ "kind": "crack-growth", "geometry": {"op": "add", "args": [...]},
  "inputs": [{"name": "W", "lo": 49, "hi": 51}], "stressRange": [90, 100],
  "constant": ["1/10000000000000", "3/10000000000000"], "exponent": [3, 3],
  "firstSize": [1, 2], "criticalSize": 20, "cycles": 50000 }
```

`geometry` is the factor `Y`, a formula tree as in `robust` certificates (it may read a table), of
input 0, the crack size, and of `inputs`, numbered from 1.

## Main definitions

* `Cert.CrackGrowthLit`, `Cert.VerifiedCrackGrowth`, `Cert.verifyCrackGrowthJson`.

## Main statements

* `Cert.VerifiedCrackGrowth.size_le`, `Cert.VerifiedCrackGrowth.cycles_le_integral`,
  `Cert.VerifiedCrackGrowth.intensity_le`, `Cert.VerifiedCrackGrowth.exists_history` (in
  `Englib.Cert.Materials.CrackGrowth.Meaning`).

## Tags

certificate, JSON, crack growth, Paris law, stress intensity, fatigue
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.CrackGrowth

/-- Raw (untrusted) `crack-growth` certificate. -/
structure CrackGrowthLit where
  /-- Must be `"crack-growth"`. -/
  kind : String
  /-- The geometry factor `Y` (JSON tree): input 0 is the crack size. -/
  geometry : Json
  /-- The other inputs of the geometry factor, with their ranges. -/
  inputs : Option (Array InputLit) := none
  /-- The range of the stress range of a cycle. -/
  stressRange : Array RatLit
  /-- The range of `C`. -/
  constant : Array RatLit
  /-- The range of `m`. -/
  exponent : Array RatLit
  /-- The range of the size at the start. -/
  firstSize : Array RatLit
  /-- The size that the crack may not pass. -/
  criticalSize : RatLit
  /-- The number of cycles claimed. -/
  cycles : Nat
  /-- The width of the steps, as a share of the crack size (`1/200` if left out). -/
  step : Option RatLit := none
  /-- The range of the greatest stress of a cycle. -/
  maxStress : Option (Array RatLit) := none
  /-- The toughness. -/
  toughness : Option RatLit := none
  /-- Name of the part (for the report). -/
  name : Option String := none
  deriving FromJson

/-- The width of the steps when the certificate gives none. A smaller one brings the number of
cycles closer to the integral and takes longer; any one is safe. -/
def crackStep : Rat := 1 / 200

/-- A verified `crack-growth` certificate. -/
structure VerifiedCrackGrowth where
  /-- The crack, the law and the ranges. -/
  data : Data
  /-- **Proof** of the test. -/
  ok : data.Check

/-- A range `[lo, hi]`. -/
def readRange (name : String) (a : Array RatLit) : Except String (Interval Rat) := do
  checkVector name a 2
  unless vecEntry a 0 ≤ vecEntry a 1 do
    throw s!"{name}: the first number {showShort (vecEntry a 0)} is above the second \
      {showShort (vecEntry a 1)}"
  pure ⟨vecEntry a 0, vecEntry a 1⟩

/-- The largest number of an input in a formula, plus 1. -/
def inputBound : Formula → Nat
  | .var i => i + 1
  | .const _ | .pi => 0
  | .add a b | .sub a b | .mul a b | .div a b | .minOf a b | .maxOf a b | .table2 a b _
  | .curve2 a b _ => max (inputBound a) (inputBound b)
  | .neg a | .pow a _ | .sqrt a | .exp a | .log a | .sin a | .cos a | .atan a | .asin a
  | .absOf a | .table a _ | .curve a _ => inputBound a

/-- Why the steps give no number of cycles, in words. -/
def noTotalText (d : Data) : String :=
  match (d.first :: d.steps maxSteps d.first.hi).find? fun I => (d.rateHi I).isNone with
  | none => "criticalSize: too many steps; give a larger step"
  | some I =>
    let where_ := s!"crack sizes from {showShort I.lo} to {showShort I.hi}"
    if d.safeOn I then
      s!"geometry: the growth cannot be computed for {where_}: outside a table, a division by 0, \
        or a factor that may not be above 0"
    else s!"the greatest stress intensity may pass the toughness for {where_}: the crack would \
      break the part before the critical size. Fix: a smaller critical size, a lower stress"

/-- Validate a raw `crack-growth` certificate. -/
def verifyCrackGrowth (c : CrackGrowthLit) : Except String VerifiedCrackGrowth := do
  unless c.kind = "crack-growth" do
    throw s!"kind: expected \"crack-growth\", got \"{c.kind}\""
  let Y ← parseFormula c.geometry
  let ins := c.inputs.getD #[]
  let mut l : List (Interval Rat) := []
  for x in ins, i in [0:ins.size] do
    if x.lo.den == 0 || x.hi.den == 0 then throw s!"inputs[{i}]: zero denominator"
    unless x.drift.isNone do throw s!"inputs[{i}]: drift is not a field here: widen the range"
    unless x.lo.toRat ≤ x.hi.toRat do throw s!"inputs[{i}] ({x.name}): lo is above hi"
    l := ⟨x.lo.toRat, x.hi.toRat⟩ :: l
  unless inputBound Y ≤ ins.size + 1 do
    throw s!"geometry: input {inputBound Y - 1} is not given (0 is the crack size, 1 to \
      {ins.size} are inputs)"
  let stress ← readRange "stressRange" c.stressRange
  let constant ← readRange "constant" c.constant
  let exponent ← readRange "exponent" c.exponent
  let first ← readRange "firstSize" c.firstSize
  checkVector "criticalSize" #[c.criticalSize] 1
  for (n, I) in [("stressRange", stress), ("constant", constant), ("exponent", exponent),
      ("firstSize", first)] do
    unless 0 < I.lo do throw s!"{n}: numbers above 0 expected"
  let ac := c.criticalSize.toRat
  unless first.hi < ac do
    throw s!"criticalSize: {showShort ac} is not above the greatest first size {showShort first.hi}"
  let step ← match c.step with
    | none => pure crackStep
    | some s => do checkVector "step" #[s] 1; pure s.toRat
  unless 0 < step ∧ step ≤ 1 do throw "step: a number above 0 and at most 1 expected"
  let fracture ← match c.maxStress, c.toughness with
    | none, none => pure none
    | some s, some k => do
      let s ← readRange "maxStress" s
      checkVector "toughness" #[k] 1
      unless 0 < s.lo ∧ 0 < k.toRat do throw "maxStress, toughness: numbers above 0 expected"
      pure (some (s, k.toRat))
    | _, _ => throw "maxStress, toughness: give both or none"
  let d : Data := ⟨Y, l.reverse, stress, constant, exponent, first, ac, step, c.cycles, fracture⟩
  if h : d.Check then pure ⟨d, h⟩
  else
    match d.total with
    | none => throw (noTotalText d)
    | some k =>
      throw (notProved s!"the critical size may be reached after {k / parts} cycles, fewer than \
        the {c.cycles} claimed, with the worst values of the ranges. Fix: at most {k / parts} \
        cycles, a smaller first size, or, for a slightly better number, a smaller step than \
        {showShort step}")

/-- `verifyCrackGrowth` of a certificate's JSON value. -/
def verifyCrackGrowthOfJson (j : Json) : Except String VerifiedCrackGrowth := do
  let c ← fromJson? (α := CrackGrowthLit) j
  verifyCrackGrowth c

/-- Parse a JSON string and `verifyCrackGrowth` it. -/
def verifyCrackGrowthJson (s : String) : Except String VerifiedCrackGrowth := do
  let j ← Json.parse s
  verifyCrackGrowthOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsCrackGrowth

open Englib.Run Englib.Cert Englib.CrackGrowth

/-- Checks `crack-growth` certificates. -/
def checkCrackGrowth : KindCheck := .json fun j => do
  let V ← verifyCrackGrowthOfJson j
  let d := V.data
  let k := (d.total.getD 0) / parts
  let safe := match d.fracture with
    | none => ""
    | some (_, t) => s!"; the greatest stress intensity stays within {showShort t} up to that size"
  pure ("size-within-limit",
    s!"  (a crack of at most {showShort d.first.hi} does not pass {showShort d.critical} within \
      {d.cycles} cycles; {k} are proved, in {(d.steps maxSteps d.first.hi).length} steps{safe}; ",
    ["Paris' law with its constants, in the units of the certificate, for this material, \
        environment and stress ratio, also for the smallest crack",
      "the geometry factor, and that the crack at the start is not larger",
      "the cycles of the real load have at most this stress range"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "crack-growth", check := checkCrackGrowth }]

end Englib.Cert.Kinds.MaterialsCrackGrowth

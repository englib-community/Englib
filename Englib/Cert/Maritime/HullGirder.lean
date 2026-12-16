/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.HullGirder

/-!
# Hull girder certificates (JSON)

A `hull-girder` certificate claims that, in every load case, the bending stress of a ship's hull
(`Englib.Maritime.HullGirder`) stays at most the allowed stress: `|Msw + Mw| / Z ≤ σa`:

```json
{ "kind": "hull-girder", "cases": [{"stillWater": {...}, "wave": {...}}, ...],
  "sectionModulus": {...}, "allowedStress": {...} }
```

Units: N·m (signs distinguish hogging and sagging), m³ (at the deck or the bottom, whichever is
smaller), Pa. The wave moments and the allowed stress come from the rules of a classification
society, which Englib does not transcribe: the certificate carries them.

## Main definitions

* `Cert.HullLit`, `Cert.VerifiedHull`, `Cert.verifyHullJson`.

## Main statements

* `Cert.VerifiedHull.stress_le`: **in every case, the stress is at most the allowed stress**.

## Tags

certificate, JSON, hull girder, longitudinal strength, ship
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A load case (raw). -/
structure HullCaseLit where
  /-- Still-water bending moment (N·m). -/
  stillWater : RatLit
  /-- Wave bending moment (N·m). -/
  wave : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure HullLit where
  /-- Must be `"hull-girder"`. -/
  kind : String
  /-- The load cases. -/
  cases : Array HullCaseLit
  /-- Section modulus (m³). -/
  sectionModulus : RatLit
  /-- Allowed stress (Pa). -/
  allowedStress : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `hull-girder` certificate. -/
structure VerifiedHull where
  /-- The load cases: still-water and wave moments. -/
  cases : List (ℚ × ℚ)
  /-- Section modulus (m³). -/
  Z : ℚ
  /-- Allowed stress (Pa). -/
  σa : ℚ
  /-- **Checked**: `Z > 0`. -/
  hZ : 0 < Z
  /-- **Checked**: every case. -/
  ok : ∀ p ∈ cases, |p.1 + p.2| ≤ σa * Z

/-- **In every load case, the stress is at most the allowed stress.** -/
theorem VerifiedHull.stress_le (V : VerifiedHull) {p : ℚ × ℚ} (hp : p ∈ V.cases) :
    HullGirder.stress p.1 p.2 V.Z ≤ V.σa :=
  (HullGirder.stress_le_iff V.hZ).2 (V.ok p hp)

/-- Validate a raw `hull-girder` certificate. -/
def verifyHull (c : HullLit) : Except String VerifiedHull := do
  unless c.kind = "hull-girder" do throw s!"kind: expected \"hull-girder\", got \"{c.kind}\""
  if c.cases.isEmpty then throw "cases: no load case"
  checkVector "cases" (c.cases.map (·.stillWater) ++ c.cases.map (·.wave)) (2 * c.cases.size)
  checkVector "data" #[c.sectionModulus, c.allowedStress] 2
  let cases := c.cases.toList.map fun p => (p.stillWater.toRat, p.wave.toRat)
  let Z := c.sectionModulus.toRat
  let σa := c.allowedStress.toRat
  if h : 0 < Z ∧ ∀ p ∈ cases, |p.1 + p.2| ≤ σa * Z then
    pure ⟨cases, Z, σa, h.1, h.2⟩
  else
    unless decide (0 < Z) do throw "sectionModulus: must be positive"
    for p in cases, i in [0:cases.length] do
      unless decide (|p.1 + p.2| ≤ σa * Z) do
        let s := HullGirder.stress p.1 p.2 Z
        let mode := if p.1 + p.2 < 0 then "sagging" else "hogging"
        throw s!"cases[{i}]: the hull bends ({mode}) with a stress of {showShort (s / 1000000)} \
          MPa, above the {showShort (σa / 1000000)} MPa allowed{beyondText s σa}. A larger \
          section modulus, or a loading that lowers the still-water moment, is needed"
    throw "hull-girder: refused"

/-- Parse a JSON string and `verifyHull` it. -/
def verifyHullJson (s : String) : Except String VerifiedHull := do
  let j ← Json.parse s
  let c ← fromJson? (α := HullLit) j
  verifyHull c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeHullGirder

open Englib.Run Englib.Cert

/-- Checks `hull-girder` certificates. -/
def checkHull : KindCheck := .simple fun contents => do
  let V ← verifyHullJson contents
  let worst := V.cases.foldl (fun m p => max m (HullGirder.stress p.1 p.2 V.Z)) 0
  pure ("girder-ok",
    s!"  ({V.cases.length} load cases, highest stress {showShort (worst / 1000000)} MPa, " ++
      s!"{showShort (V.σa / 1000000)} MPa allowed; ",
    ["the hull as a beam; the section modulus at the deck and the bottom",
      "wave moments and allowed stress from the rules of a classification society"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hull-girder", check := checkHull }]

end Englib.Cert.Kinds.MaritimeHullGirder

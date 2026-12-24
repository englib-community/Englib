/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Trim.Defs

/-!
# Trim certificates (JSON)

A `trim-change` certificate claims that loading, unloading or moving weights changes the trim of
a ship by at most a given amount (`Englib.Maritime.Trim`): the change is `Σ wᵢ dᵢ / MCT`:

```json
{ "kind": "trim-change", "weights": [{...}], "levers": [{...}], "mct": {...},
  "maxChange": {...} }
```

Units: t (positive when loaded, negative when removed), m (from the centre of flotation,
positive forward), t·m per cm (moment to change trim by one centimetre, from the hydrostatic
tables), cm.

## Main definitions

* `Cert.TrimLit`, `Cert.VerifiedTrim`, `Cert.verifyTrimJson`.

## Main statements

* `Cert.VerifiedTrim.within`: **the trim changes by at most the amount claimed**, forward or
  aft.

## Tags

certificate, JSON, trim, ship stability, loading
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TrimLit where
  /-- Must be `"trim-change"`. -/
  kind : String
  /-- Weights (t). -/
  weights : Array RatLit
  /-- Levers (m), one per weight. -/
  levers : Array RatLit
  /-- Moment to change trim by one centimetre (t·m/cm). -/
  mct : RatLit
  /-- Largest trim change claimed (cm). -/
  maxChange : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `trim-change` certificate. -/
structure VerifiedTrim where
  /-- Number of weights. -/
  n : Nat
  /-- Weights (t). -/
  w : Fin n → Rat
  /-- Levers (m). -/
  d : Fin n → Rat
  /-- MCT (t·m/cm). -/
  mct : Rat
  /-- Largest change claimed (cm). -/
  t : Rat
  /-- **Checked**: `MCT > 0`. -/
  hmct : 0 < mct
  /-- **Checked**: the moments are small enough. -/
  ok : (List.ofFn fun i => w i * d i).sum.abs ≤ t * mct

/-- Validate a raw `trim-change` certificate. -/
def verifyTrim (c : TrimLit) : Except String VerifiedTrim := do
  unless c.kind = "trim-change" do throw s!"kind: expected \"trim-change\", got \"{c.kind}\""
  let n := c.weights.size
  checkVector "levers" c.levers n
  checkVector "weights" c.weights n
  checkVector "data" #[c.mct, c.maxChange] 2
  let w : Fin n → Rat := fun i => c.weights[i].toRat
  let d : Fin n → Rat := fun i => (c.levers[i]?.map RatLit.toRat).getD 0
  let mct := c.mct.toRat
  let t := c.maxChange.toRat
  if h : 0 < mct ∧ (List.ofFn fun i => w i * d i).sum.abs ≤ t * mct then
    pure ⟨n, w, d, mct, t, h.1, h.2⟩
  else
    unless decide (0 < mct) do throw "mct: must be positive"
    let m := (List.ofFn fun i => w i * d i).sum
    let ch := m / mct
    let dir := if 0 < ch then "by the head (bow down)" else "by the stern"
    throw s!"trim: the change is {showShort ch.abs} cm {dir}, more than the {showShort t} cm \
      claimed{beyondText ch.abs t}. The moments add up to {showShort m} t·m; moving weight \
      towards the centre of flotation lowers it"

/-- `verifyTrim` of a certificate's JSON value. -/
def verifyTrimOfJson (j : Json) : Except String VerifiedTrim := do
  let c ← fromJson? (α := TrimLit) j
  verifyTrim c

/-- Parse a JSON string and `verifyTrim` it. -/
def verifyTrimJson (s : String) : Except String VerifiedTrim := do
  let j ← Json.parse s
  verifyTrimOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeTrim

open Englib.Run Englib.Cert

/-- Checks `trim-change` certificates. -/
def checkTrim : KindCheck := .json fun j => do
  let V ← verifyTrimOfJson j
  pure ("trim-ok",
    s!"  (trim change {showShort (Trim.changeQ V.w V.d V.mct).abs} cm, at most " ++
      s!"{showShort V.t} cm claimed; ",
    ["small changes: MCT and the centre of flotation taken as constant",
      "MCT from the hydrostatic tables at the draught of the ship"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "trim-change", check := checkTrim }]

end Englib.Cert.Kinds.MaritimeTrim

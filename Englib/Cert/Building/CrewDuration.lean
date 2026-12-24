/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.Crew.Defs

/-!
# Crew duration certificates (JSON)

A `crew-duration` certificate claims that `n` crews finish a quantity of work within a time, and so
do more crews when the work can be shared (`Englib.Building.Crew`): the duration is `Q / (n p)` for
the productivity `p` of one crew.

```json
{ "kind": "crew-duration", "quantity": {...}, "crews": {...}, "productivity": {...}, "maxDays":
  {...} }
```

Units: the work's unit (m², m³, units) for `Q`, work per day for `p`, days.

## Main definitions

* `Cert.CrewDurationLit`, `Cert.VerifiedCrewDuration`, `Cert.verifyCrewDurationJson`.

## Main statements

* `Cert.VerifiedCrewDuration.done` (in `Englib.Cert.Building.CrewDuration.Meaning`): **the work is
  done within the time claimed**.

## Tags

certificate, JSON, construction planning, crew, productivity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CrewDurationLit where
  /-- Must be `"crew-duration"`. -/
  kind : String
  /-- Quantity of work. -/
  quantity : RatLit
  /-- Number of crews. -/
  crews : RatLit
  /-- Output of one crew per day. -/
  productivity : RatLit
  /-- Largest duration claimed (days). -/
  maxDays : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the duration at most the claim. -/
def CrewDurationCheck (Q n p T : Rat) : Prop :=
  0 ≤ Q ∧ 0 < n ∧ 0 < p ∧ Crew.durationQ Q n p ≤ T

instance (Q n p T : Rat) : Decidable (CrewDurationCheck Q n p T) := by
  unfold CrewDurationCheck; infer_instance

/-- A verified `crew-duration` certificate. -/
structure VerifiedCrewDuration where
  /-- Quantity of work. -/
  Q : Rat
  /-- Number of crews. -/
  n : Rat
  /-- Output of one crew per day. -/
  p : Rat
  /-- Largest duration claimed (days). -/
  T : Rat
  /-- **Proof** of the check. -/
  ok : CrewDurationCheck Q n p T

/-- Validate a raw `crew-duration` certificate. -/
def verifyCrewDuration (cert : CrewDurationLit) : Except String VerifiedCrewDuration := do
  unless cert.kind = "crew-duration" do
    throw s!"kind: expected \"crew-duration\", got \"{cert.kind}\""
  checkVector "data" #[cert.quantity, cert.crews, cert.productivity, cert.maxDays] 4
  let Q := cert.quantity.toRat
  let n := cert.crews.toRat
  let p := cert.productivity.toRat
  let T := cert.maxDays.toRat
  if hok : CrewDurationCheck Q n p T then
    pure ⟨Q, n, p, T, hok⟩
  else
    unless decide (0 ≤ Q) do throw "quantity: must not be negative"
    unless decide (0 < n ∧ 0 < p) do throw "crews, productivity: must be positive"
    throw s!"duration: {showShort (Crew.durationQ Q n p)} days, more than the {showShort T} \
      claimed. {showShort (Q / (p * T))} crews would do it"

/-- `verifyCrewDuration` of a certificate's JSON value. -/
def verifyCrewDurationOfJson (j : Json) : Except String VerifiedCrewDuration := do
  let cert ← fromJson? (α := CrewDurationLit) j
  verifyCrewDuration cert

/-- Parse a JSON string and `verifyCrewDuration` it. -/
def verifyCrewDurationJson (s : String) : Except String VerifiedCrewDuration := do
  let j ← Json.parse s
  verifyCrewDurationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingCrewDuration

open Englib.Run Englib.Cert

/-- Checks `crew-duration` certificates. -/
def checkCrewDuration : KindCheck := .json fun j => do
  let V ← verifyCrewDurationOfJson j
  pure ("on-time",
    s!"  ({showShort (Crew.durationQ V.Q V.n V.p)} days; ",
    ["work that can be shared without crews getting in each other's way",
      "the productivity of one crew measured on similar work"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "crew-duration", check := checkCrewDuration }]

end Englib.Cert.Kinds.BuildingCrewDuration

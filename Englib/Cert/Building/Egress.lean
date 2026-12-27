/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.Egress.Defs

/-!
# Egress width certificates (JSON)

An `egress-width` certificate claims that the exits of a room or a floor are wide enough for its
occupants (`Englib.Building.Egress`): at `w` of exit width per person, a total width `W` serves
`W / w` people.

```json
{ "kind": "egress-width", "width": {...}, "perPerson": {...}, "occupants": {...} }
```

Units: m (or mm) for both widths; persons. The width per person comes from the code that
applies, which the certificate carries; Englib does not transcribe it.

## Main definitions

* `Cert.EgressLit`, `Cert.VerifiedEgress`, `Cert.verifyEgressJson`.

## Main statements

* `Cert.VerifiedEgress.enough` (in `Englib.Cert.Building.Egress.Meaning`): **the exits serve all the
  occupants**.

## Tags

certificate, JSON, egress, exit width, fire safety
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EgressLit where
  /-- Must be `"egress-width"`. -/
  kind : String
  /-- Total exit width. -/
  width : RatLit
  /-- Exit width required per person (same unit). -/
  perPerson : RatLit
  /-- Number of occupants. -/
  occupants : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive width per person and enough width. -/
def EgressCheck (W w P : Rat) : Prop :=
  0 < w ∧ P * w ≤ W

instance (W w P : Rat) : Decidable (EgressCheck W w P) := by
  unfold EgressCheck; infer_instance

/-- A verified `egress-width` certificate. -/
structure VerifiedEgress where
  /-- Total exit width. -/
  W : Rat
  /-- Exit width required per person (same unit). -/
  w : Rat
  /-- Number of occupants. -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : EgressCheck W w P
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("occupants", P)]

/-- Validate a raw `egress-width` certificate. -/
def verifyEgress (c : EgressLit) : Except String VerifiedEgress := do
  unless c.kind = "egress-width" do
    throw s!"kind: expected \"egress-width\", got \"{c.kind}\""
  checkVector "data" #[c.width, c.perPerson, c.occupants] 3
  let W := c.width.toRat
  let w := c.perPerson.toRat
  let P := c.occupants.toRat
  let hs ← possible? [("occupants", P)]
  if h : EgressCheck W w P then
    pure ⟨W, w, P, h, hs.down⟩
  else
    unless decide (0 < w) do throw "perPerson: must be positive"
    throw s!"exits: {showShort W} wide serve {showShort (Egress.capacityQ W w)} people, fewer than \
      the {showShort P} occupants. They need {showShort (P * w - W)} more width"

/-- `verifyEgress` of a certificate's JSON value. -/
def verifyEgressOfJson (j : Json) : Except String VerifiedEgress := do
  let c ← fromJson? (α := EgressLit) j
  verifyEgress c

/-- Parse a JSON string and `verifyEgress` it. -/
def verifyEgressJson (s : String) : Except String VerifiedEgress := do
  let j ← Json.parse s
  verifyEgressOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingEgress

open Englib.Run Englib.Cert

/-- Checks `egress-width` certificates. -/
def checkEgress : KindCheck := .json fun j => do
  let V ← verifyEgressOfJson j
  pure ("exits-ok",
    s!"  (serve {showShort (Egress.capacityQ V.W V.w)} people; ",
    ["the width per person from the code that applies (cited by the author)",
      "width only: travel distance, number of exits and their separation are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "egress-width", check := checkEgress }]

end Englib.Cert.Kinds.BuildingEgress

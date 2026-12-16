/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.Egress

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

* `Cert.VerifiedEgress.enough`: **the exits serve all the occupants**.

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
def EgressCheck (W w P : ℚ) : Prop :=
  0 < w ∧ P * w ≤ W

instance (W w P : ℚ) : Decidable (EgressCheck W w P) := by
  unfold EgressCheck; infer_instance

/-- A verified `egress-width` certificate. -/
structure VerifiedEgress where
  /-- Total exit width. -/
  W : ℚ
  /-- Exit width required per person (same unit). -/
  w : ℚ
  /-- Number of occupants. -/
  P : ℚ
  /-- **Proof** of the check. -/
  ok : EgressCheck W w P

/-- **The exits serve all the occupants.** -/
theorem VerifiedEgress.enough (V : VerifiedEgress) : V.P ≤ Egress.capacity V.W V.w :=
  (Egress.enough_iff V.ok.1).2 V.ok.2

/-- Validate a raw `egress-width` certificate. -/
def verifyEgress (c : EgressLit) : Except String VerifiedEgress := do
  unless c.kind = "egress-width" do
    throw s!"kind: expected \"egress-width\", got \"{c.kind}\""
  checkVector "data" #[c.width, c.perPerson, c.occupants] 3
  let W := c.width.toRat
  let w := c.perPerson.toRat
  let P := c.occupants.toRat
  if h : EgressCheck W w P then
    pure ⟨W, w, P, h⟩
  else
    unless decide (0 < w) do throw "perPerson: must be positive"
    throw s!"exits: {showShort W} wide serve {showShort (Egress.capacity W w)} people, fewer than \
      the {showShort P} occupants. They need {showShort (P * w - W)} more width"

/-- Parse a JSON string and `verifyEgress` it. -/
def verifyEgressJson (s : String) : Except String VerifiedEgress := do
  let j ← Json.parse s
  let c ← fromJson? (α := EgressLit) j
  verifyEgress c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingEgress

open Englib.Run Englib.Cert

/-- Checks `egress-width` certificates. -/
def checkEgress : KindCheck := .simple fun contents => do
  let V ← verifyEgressJson contents
  pure ("exits-ok",
    s!"  (serve {showShort (Egress.capacity V.W V.w)} people; ",
    ["the width per person from the code that applies (cited by the author)",
      "width only: travel distance, number of exits and their separation are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "egress-width", check := checkEgress }]

end Englib.Cert.Kinds.BuildingEgress

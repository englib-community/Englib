/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Cable.Cable

/-!
# Cable certificates (JSON)

A `cable` certificate claims that a cable carries a uniform load and does not sag too much.

```json
{ "kind": "cable", "span": {}, "load": {}, "pull": {}, "strength": {}, "sag": {} }
```

## Main definitions

* `Cert.CableLit`, `Cert.VerifiedCable`, `Cert.verifyCableJson`.

## Main statements

* `Cert.VerifiedCable.ok'`: what is proved.

## Implementation notes

Load uniform along the span; no wind, no temperature.

## Tags

certificate, JSON, cable
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CableLit where
  /-- Must be `"cable"`. -/
  kind : String
  /-- Span. -/
  span : RatLit
  /-- Load per unit of span. -/
  load : RatLit
  /-- Horizontal pull. -/
  pull : RatLit
  /-- Largest pull the cable can carry. -/
  strength : RatLit
  /-- Largest allowed sag. -/
  sag : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified cable certificate. -/
structure VerifiedCable where
  /-- The data. -/
  data : Cable.Design
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The cable carries the load and does not sag too much.** -/
theorem VerifiedCable.ok' (V : VerifiedCable) {y s : ℝ → ℝ}
    (hc : Cable.IsCable V.data.pull V.data.load V.data.span y s) :
    (∀ x : ℝ, 0 ≤ x → x ≤ V.data.span →
      (V.data.pull : ℝ) ^ 2 * (1 + s x ^ 2) ≤ (V.data.strength : ℝ) ^ 2) ∧
      -y (V.data.span / 2) ≤ V.data.sag := Cable.Design.ok V.ok hc

/-- The sag of the cable as a function of span, load and pull, and those inputs by name, for
advice (`adviseOk`, `adviseFail`). -/
def cableModel (p : Cable.Design) : (Array ℚ → ℚ) × Array (String × ℚ) :=
  (fun xs => xs.getD 1 0 * xs.getD 0 0 ^ 2 / (8 * xs.getD 2 0),
    #[("span", p.span), ("load", p.load), ("pull", p.pull)])

/-- Validate a raw `cable` certificate. -/
def verifyCable (c : CableLit) : Except String VerifiedCable := do
  unless c.kind = "cable" do throw s!"kind: expected \"cable\", got \"{c.kind}\""
  checkVector "data" #[c.span, c.load, c.pull, c.strength, c.sag] 5
  let p : Cable.Design :=
    ⟨c.span.toRat, c.load.toRat, c.pull.toRat, c.strength.toRat, c.sag.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 < p.span ∧ 0 ≤ p.load ∧ 0 < p.pull ∧ 0 ≤ p.strength) do
      throw "data: a value has the wrong sign"
    if p.sag < p.load * p.span ^ 2 / (8 * p.pull) then
      let v := p.load * p.span ^ 2 / (8 * p.pull)
      throw s!"the sag is {showShort v}, more than the {showShort p.sag} allowed\
        {beyondText v p.sag}.{(fun (f, xs) => adviseFail f xs p.sag true) (cableModel p)}"
    -- the pull at a support, rounded up to 3 decimals (for the message only)
    let ends := p.pull ^ 2 + (p.load * p.span / 2) ^ 2
    let endPull : ℚ := ((Nat.sqrt (ends * 1000000).ceil.toNat + 1 : ℕ) : ℚ) / 1000
    throw s!"the pull at the supports is up to about {showShort endPull}, more than the \
      strength {showShort p.strength}{beyondText endPull p.strength}. Fix: a cable with a \
      strength of at least {showShort endPull}, or less pull (then the cable sags more)"

/-- Parse a JSON string and `verifyCable` it. -/
def verifyCableJson (s : String) : Except String VerifiedCable := do
  let j ← Json.parse s
  let c ← fromJson? (α := CableLit) j
  verifyCable c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilCableCable

open Englib.Run Englib.Cert

/-- Checks `cable` certificates. -/
def checkCable : KindCheck := .custom fun kind contents report => do
  match verifyCableJson contents with
  | .ok V =>
    let evidence := ["loads and strength", "wind, temperature and anchors"]
    report true [("kind", kind), ("verdict", "cable-ok"), ("evidenceNeeded", toJson evidence)]
      (s!"  (span {showShort V.data.span}; \
        {(fun (f, xs) => adviseOk f xs V.data.sag true "sag") (cableModel V.data)}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cable", check := checkCable }]

end Englib.Cert.Kinds.CivilCableCable

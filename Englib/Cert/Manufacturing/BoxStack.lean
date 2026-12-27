/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Packaging.Defs

/-!
# Box stacking certificates (JSON)

A `box-stack` certificate claims that `n` boxes of weight `w` can be stacked: the bottom box carries
`(n − 1) w`, which times a safety factor `s` stays at most its compression strength (BCT)
(`Englib.Manufacturing.Packaging`); fewer boxes are safe too.

```json
{ "kind": "box-stack", "boxes": 1, "weight": {...}, "strength": {...}, "safety": {...} }
```

Units: N (or kgf) for the weight and the strength; the factor has none.

## Main definitions

* `Cert.BoxStackLit`, `Cert.VerifiedBoxStack`, `Cert.verifyBoxStackJson`.

## Main statements

* `Cert.VerifiedBoxStack.holds` (in `Englib.Cert.Manufacturing.BoxStack.Meaning`): **the bottom box
  holds the stack**, and every lower stack.

## Tags

certificate, JSON, packaging, box compression test, stacking
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BoxStackLit where
  /-- Must be `"box-stack"`. -/
  kind : String
  /-- Number of boxes in the stack. -/
  boxes : Nat
  /-- Weight of one filled box. -/
  weight : RatLit
  /-- Compression strength of a box (BCT). -/
  strength : RatLit
  /-- Safety factor, from the method that applies (storage time, humidity). -/
  safety : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive weight and factor and `s (n − 1) w ≤ BCT`. -/
def BoxStackCheck (n : Nat) (w bct s : Rat) : Prop :=
  0 < w ∧ 0 < s ∧ s * Packaging.bottomLoad n w ≤ bct

instance (n : Nat) (w bct s : Rat) : Decidable (BoxStackCheck n w bct s) := by
  unfold BoxStackCheck; infer_instance

/-- A verified `box-stack` certificate. -/
structure VerifiedBoxStack where
  /-- Number of boxes in the stack. -/
  n : Nat
  /-- Weight of one filled box. -/
  w : Rat
  /-- Compression strength of a box (BCT). -/
  bct : Rat
  /-- Safety factor, from the method that applies (storage time, humidity). -/
  s : Rat
  /-- **Proof** of the check. -/
  ok : BoxStackCheck n w bct s
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("strength", bct)]

/-- Validate a raw `box-stack` certificate. -/
def verifyBoxStack (cert : BoxStackLit) : Except String VerifiedBoxStack := do
  unless cert.kind = "box-stack" do
    throw s!"kind: expected \"box-stack\", got \"{cert.kind}\""
  checkVector "data" #[cert.weight, cert.strength, cert.safety] 3
  let n := cert.boxes
  needSome "boxes" "box" n
  let w := cert.weight.toRat
  let bct := cert.strength.toRat
  let s := cert.safety.toRat
  let hs ← possible? [("strength", bct)]
  if hok : BoxStackCheck n w bct s then
    pure ⟨n, w, bct, s, hok, hs.down⟩
  else
    unless decide (0 < w ∧ 0 < s) do throw "weight, safety: must be positive"
    throw s!"stack: the bottom box carries {showShort (Packaging.bottomLoad n w)}, times \
      {showShort s} above its strength of {showShort bct}. At most \
      {Packaging.maxStackQ bct s w} boxes"

/-- `verifyBoxStack` of a certificate's JSON value. -/
def verifyBoxStackOfJson (j : Json) : Except String VerifiedBoxStack := do
  let cert ← fromJson? (α := BoxStackLit) j
  verifyBoxStack cert

/-- Parse a JSON string and `verifyBoxStack` it. -/
def verifyBoxStackJson (s : String) : Except String VerifiedBoxStack := do
  let j ← Json.parse s
  verifyBoxStackOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingBoxStack

open Englib.Run Englib.Cert

/-- Checks `box-stack` certificates. -/
def checkBoxStack : KindCheck := .json fun j => do
  let V ← verifyBoxStackOfJson j
  pure ("stack-ok",
    s!"  (bottom load {showShort (Packaging.bottomLoad V.n V.w)}; ",
    ["boxes stacked squarely, corners on corners",
      "the safety factor covers time, humidity and handling: it comes from the method used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "box-stack", check := checkBoxStack }]

end Englib.Cert.Kinds.ManufacturingBoxStack

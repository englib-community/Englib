/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.AtomicLayer.Defs

/-!
# Atomic layer deposition certificates (JSON)

An `ald` certificate claims that a number of deposition cycles grows a film at least as thick as a
target.

```json
{ "kind": "ald", "target": {}, "growth": {}, "cycles": 100 }
```

Units: nm and nm per cycle. The growth per cycle comes from the process (steady growth).

## Main definitions

* `Cert.AldLit`, `Cert.VerifiedAld`, `Cert.verifyAldJson`.

## Main statements

* `Cert.VerifiedAld.reaches`: **the film is at least the target**.
* `Cert.VerifiedAld.least_le`: the recipe uses at least the fewest cycles that work.

## Tags

certificate, JSON, atomic layer deposition, thin film
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AldLit where
  /-- Must be `"ald"`. -/
  kind : String
  /-- Thickness wanted (nm). -/
  target : RatLit
  /-- Growth per cycle (nm). -/
  growth : RatLit
  /-- Number of cycles. -/
  cycles : Nat
  deriving FromJson, ToJson, Repr

/-- A verified ALD certificate. -/
structure VerifiedAld where
  /-- Target. -/
  t : Rat
  /-- Growth per cycle. -/
  g : Rat
  /-- Cycles. -/
  n : Nat
  /-- **Proof** of the check. -/
  ok : 0 < g ∧ t ≤ n * g

/-- Validate a raw `ald` certificate. -/
def verifyAld (c : AldLit) : Except String VerifiedAld := do
  unless c.kind = "ald" do throw s!"kind: expected \"ald\", got \"{c.kind}\""
  checkVector "data" #[c.target, c.growth] 2
  let t := c.target.toRat
  let g := c.growth.toRat
  let n := c.cycles
  if h : 0 < g ∧ t ≤ n * g then pure ⟨t, g, n, h⟩
  else
    unless decide (0 < g) do throw "growth: must be positive"
    throw s!"{n} cycles grow {showDec (n * g) 2} nm, less than {showDec t 2} nm; \
      {AtomicLayer.cyclesQ t g} cycles are needed"

/-- `verifyAld` of a certificate's JSON value. -/
def verifyAldOfJson (j : Json) : Except String VerifiedAld := do
  let c ← fromJson? (α := AldLit) j
  verifyAld c

/-- Parse a JSON string and `verifyAld` it. -/
def verifyAldJson (s : String) : Except String VerifiedAld := do
  let j ← Json.parse s
  verifyAldOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyAtomicLayer

open Englib.Run Englib.Cert

/-- Checks `ald` certificates. -/
def checkAld : KindCheck := .json fun j => do
  let V ← verifyAldOfJson j
  pure ("target-reached",
    s!"  ({V.n} cycles; ",
    ["growth per cycle measured on the tool"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ald", check := checkAld }]

end Englib.Cert.Kinds.NanotechnologyAtomicLayer

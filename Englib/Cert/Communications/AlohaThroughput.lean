/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# ALOHA throughput certificates (JSON)

An `aloha-throughput` certificate claims that pure ALOHA at an offered load gets at least a
throughput (`Englib.Communications.Aloha`): `G e^(−2G)`, with the exponential bounded exactly, and
never more than `1 / (2e)`.

```json
{ "kind": "aloha-throughput", "load": {...}, "minThroughput": {...} }
```

Units: frames per frame time.

## Main definitions

* `Cert.AlohaThroughputLit`, `Cert.VerifiedAlohaThroughput`, `Cert.verifyAlohaThroughputJson`.

## Main statements

* `Cert.VerifiedAlohaThroughput.throughput_ge` (in
  `Englib.Cert.Communications.AlohaThroughput.Meaning`): **the channel carries at least the
  throughput
  claimed**.

## Tags

certificate, JSON, ALOHA, random access, throughput
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AlohaThroughputLit where
  /-- Must be `"aloha-throughput"`. -/
  kind : String
  /-- Offered load. -/
  load : RatLit
  /-- Smallest throughput claimed. -/
  minThroughput : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a load not negative and `G` times a lower bound of `e^(−2G)` at least the claim. -/
def AlohaThroughputCheck (G S : Rat) : Prop :=
  0 ≤ G ∧ S ≤ G * ExpBounds.expLoQ (-(2 * G))

instance (G S : Rat) : Decidable (AlohaThroughputCheck G S) := by
  unfold AlohaThroughputCheck; infer_instance

/-- A verified `aloha-throughput` certificate. -/
structure VerifiedAlohaThroughput where
  /-- Offered load. -/
  G : Rat
  /-- Smallest throughput claimed. -/
  S : Rat
  /-- **Proof** of the check. -/
  ok : AlohaThroughputCheck G S

/-- Validate a raw `aloha-throughput` certificate. -/
def verifyAlohaThroughput (cert : AlohaThroughputLit) : Except String VerifiedAlohaThroughput := do
  unless cert.kind = "aloha-throughput" do
    throw s!"kind: expected \"aloha-throughput\", got \"{cert.kind}\""
  checkVector "data" #[cert.load, cert.minThroughput] 2
  let G := cert.load.toRat
  let S := cert.minThroughput.toRat
  if hok : AlohaThroughputCheck G S then
    pure ⟨G, S, hok⟩
  else
    unless decide (0 ≤ G) do throw "load: must not be negative"
    throw s!"throughput: about {showShort (G * ExpBounds.expLoQ (-(2 * G)))}, less than the \
      {showShort S} claimed. Pure ALOHA never passes 1/(2e), about 0.184"

/-- `verifyAlohaThroughput` of a certificate's JSON value. -/
def verifyAlohaThroughputOfJson (j : Json) : Except String VerifiedAlohaThroughput := do
  let cert ← fromJson? (α := AlohaThroughputLit) j
  verifyAlohaThroughput cert

/-- Parse a JSON string and `verifyAlohaThroughput` it. -/
def verifyAlohaThroughputJson (s : String) : Except String VerifiedAlohaThroughput := do
  let j ← Json.parse s
  verifyAlohaThroughputOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsAlohaThroughput

open Englib.Run Englib.Cert

/-- Checks `aloha-throughput` certificates. -/
def checkAlohaThroughput : KindCheck := .json fun j => do
  let V ← verifyAlohaThroughputOfJson j
  pure ("throughput-ok",
    s!"  (S ≥ {showShort (V.G * ExpBounds.expLoQ (-(2 * V.G)))}; ",
    ["Poisson offered load, both frames lost in a collision, no capture",
      "retransmissions are part of the offered load"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "aloha-throughput", check := checkAlohaThroughput }]

end Englib.Cert.Kinds.CommunicationsAlohaThroughput

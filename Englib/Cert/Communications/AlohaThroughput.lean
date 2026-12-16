/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp
public import Englib.Communications.Aloha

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

* `Cert.VerifiedAlohaThroughput.throughput_ge`: **the channel carries at least the throughput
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
def AlohaThroughputCheck (G S : ℚ) : Prop :=
  0 ≤ G ∧ S ≤ G * ExpBounds.expLo (-(2 * G))

instance (G S : ℚ) : Decidable (AlohaThroughputCheck G S) := by
  unfold AlohaThroughputCheck; infer_instance

/-- A verified `aloha-throughput` certificate. -/
structure VerifiedAlohaThroughput where
  /-- Offered load. -/
  G : ℚ
  /-- Smallest throughput claimed. -/
  S : ℚ
  /-- **Proof** of the check. -/
  ok : AlohaThroughputCheck G S

/-- **The channel carries at least the throughput claimed**, which is at most `1 / (2e)`. -/
theorem VerifiedAlohaThroughput.throughput_ge (V : VerifiedAlohaThroughput) :
    (V.S : ℝ) ≤ Aloha.throughput V.G ∧ (V.S : ℝ) ≤ 1 / (2 * Real.exp 1) := by
  obtain ⟨hG, hS⟩ := V.ok
  have e := ExpBounds.expLo_le (-(2 * V.G))
  push_cast at e
  have hG' : (0 : ℝ) ≤ V.G := by exact_mod_cast hG
  have h2 : ((V.S : ℚ) : ℝ) ≤ ((V.G * ExpBounds.expLo (-(2 * V.G)) : ℚ) : ℝ) := by
    exact_mod_cast hS
  push_cast at h2
  have h3 : (V.S : ℝ) ≤ Aloha.throughput V.G := by
    unfold Aloha.throughput
    exact h2.trans (mul_le_mul_of_nonneg_left e hG')
  exact ⟨h3, h3.trans (Aloha.throughput_le _)⟩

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
    throw s!"throughput: about {showShort (G * ExpBounds.expLo (-(2 * G)))}, less than the \
      {showShort S} claimed. Pure ALOHA never passes 1/(2e), about 0.184"

/-- Parse a JSON string and `verifyAlohaThroughput` it. -/
def verifyAlohaThroughputJson (s : String) : Except String VerifiedAlohaThroughput := do
  let j ← Json.parse s
  let cert ← fromJson? (α := AlohaThroughputLit) j
  verifyAlohaThroughput cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsAlohaThroughput

open Englib.Run Englib.Cert

/-- Checks `aloha-throughput` certificates. -/
def checkAlohaThroughput : KindCheck := .simple fun contents => do
  let V ← verifyAlohaThroughputJson contents
  pure ("throughput-ok",
    s!"  (S ≥ {showShort (V.G * ExpBounds.expLo (-(2 * V.G)))}; ",
    ["Poisson offered load, both frames lost in a collision, no capture",
      "retransmissions are part of the offered load"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "aloha-throughput", check := checkAlohaThroughput }]

end Englib.Cert.Kinds.CommunicationsAlohaThroughput

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Antenna

/-!
# EIRP limit certificates (JSON)

An `eirp-limit` certificate claims that a transmitter, with its antenna gain and feeder losses,
radiates at most a limit of equivalent isotropic radiated power, and so at any lower power
(`Englib.Communications.Antenna`): in decibels, `EIRP = P + G − L`.

```json
{ "kind": "eirp-limit", "power": {...}, "gain": {...}, "losses": {...}, "limit": {...} }
```

Units: dBW (or dBm) for the power and the limit, dBi for the gain, dB for the losses. The limit
comes from the licence or the regulation that applies, which the certificate carries.

## Main definitions

* `Cert.EirpLit`, `Cert.VerifiedEirp`, `Cert.verifyEirpJson`.

## Main statements

* `Cert.VerifiedEirp.eirp_le`: **the EIRP is at most the limit**, at this power and any lower one.

## Tags

certificate, JSON, EIRP, antenna gain, radiated power
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EirpLit where
  /-- Must be `"eirp-limit"`. -/
  kind : String
  /-- Transmitter power (dBW or dBm). -/
  power : RatLit
  /-- Antenna gain (dBi). -/
  gain : RatLit
  /-- Feeder and connector losses (dB). -/
  losses : RatLit
  /-- Largest EIRP allowed, same unit as the power. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `P + G − L ≤ limit`. -/
def EirpCheck (P G L lim : ℚ) : Prop :=
  Antenna.eirp P G L ≤ lim

instance (P G L lim : ℚ) : Decidable (EirpCheck P G L lim) := by
  unfold EirpCheck; infer_instance

/-- A verified `eirp-limit` certificate. -/
structure VerifiedEirp where
  /-- Transmitter power (dBW or dBm). -/
  P : ℚ
  /-- Antenna gain (dBi). -/
  G : ℚ
  /-- Feeder and connector losses (dB). -/
  L : ℚ
  /-- Largest EIRP allowed, same unit as the power. -/
  lim : ℚ
  /-- **Proof** of the check. -/
  ok : EirpCheck P G L lim

/-- **The EIRP is at most the limit**, at this power and any lower one. -/
theorem VerifiedEirp.eirp_le (V : VerifiedEirp) {P' : ℚ} (h : P' ≤ V.P) :
    Antenna.eirp P' V.G V.L ≤ V.lim :=
  Antenna.eirp_le_iff.2 ((Antenna.eirp_le_iff.1 V.ok).trans' h)

/-- Validate a raw `eirp-limit` certificate. -/
def verifyEirp (c : EirpLit) : Except String VerifiedEirp := do
  unless c.kind = "eirp-limit" do
    throw s!"kind: expected \"eirp-limit\", got \"{c.kind}\""
  checkVector "data" #[c.power, c.gain, c.losses, c.limit] 4
  let P := c.power.toRat
  let G := c.gain.toRat
  let L := c.losses.toRat
  let lim := c.limit.toRat
  if h : EirpCheck P G L lim then
    pure ⟨P, G, L, lim, h⟩
  else
    throw s!"EIRP: {showShort (Antenna.eirp P G L)}, above the limit of {showShort lim}. A power \
      of at most {showShort (lim - G + L)} meets it"

/-- Parse a JSON string and `verifyEirp` it. -/
def verifyEirpJson (s : String) : Except String VerifiedEirp := do
  let j ← Json.parse s
  let c ← fromJson? (α := EirpLit) j
  verifyEirp c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsEirp

open Englib.Run Englib.Cert

/-- Checks `eirp-limit` certificates. -/
def checkEirp : KindCheck := .simple fun contents => do
  let V ← verifyEirpJson contents
  pure ("within-limit",
    s!"  (EIRP {showShort (Antenna.eirp V.P V.G V.L)}; ",
    ["gain in the direction of the limit: the peak gain covers every direction",
      "the limit of the licence or regulation that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "eirp-limit", check := checkEirp }]

end Englib.Cert.Kinds.CommunicationsEirp

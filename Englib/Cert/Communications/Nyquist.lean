/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Nyquist.Defs

/-!
# Bit rate certificates (JSON)

A `nyquist-rate` certificate claims that a channel of a given bandwidth carries a bit rate with
`2ᵏ` signal levels, by Nyquist's limit (`Englib.Communications.Nyquist`): at most `2 B` symbols
per second, `k` bits each:

```json
{ "kind": "nyquist-rate", "bandwidth": {...}, "bitsPerSymbol": 4, "bitRate": {...} }
```

Units: Hz, a whole number of bits per symbol, bit/s.

## Main definitions

* `Cert.NyquistLit`, `Cert.VerifiedNyquist`, `Cert.verifyNyquistJson`.

## Main statements

* `Cert.VerifiedNyquist.fits` (in `Englib.Cert.Communications.Nyquist.Meaning`): **the bit rate is
  at most `2 B k`**, and at most the rate with any
  more levels.

## Tags

certificate, JSON, Nyquist, bandwidth, bit rate
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure NyquistLit where
  /-- Must be `"nyquist-rate"`. -/
  kind : String
  /-- Bandwidth (Hz). -/
  bandwidth : RatLit
  /-- Bits per symbol `k` (`2ᵏ` levels). -/
  bitsPerSymbol : Nat
  /-- Bit rate claimed (bit/s). -/
  bitRate : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `nyquist-rate` certificate. -/
structure VerifiedNyquist where
  /-- Bandwidth (Hz). -/
  B : Rat
  /-- Bits per symbol. -/
  k : Nat
  /-- Bit rate (bit/s). -/
  R : Rat
  /-- **Checked**: data. -/
  hB : 0 ≤ B
  /-- **Checked**: the rate fits. -/
  ok : R ≤ Nyquist.rateQ B k

/-- Validate a raw `nyquist-rate` certificate. -/
def verifyNyquist (c : NyquistLit) : Except String VerifiedNyquist := do
  unless c.kind = "nyquist-rate" do throw s!"kind: expected \"nyquist-rate\", got \"{c.kind}\""
  checkVector "data" #[c.bandwidth, c.bitRate] 2
  let B := c.bandwidth.toRat
  let k := c.bitsPerSymbol
  let R := c.bitRate.toRat
  if h : 0 ≤ B ∧ R ≤ Nyquist.rateQ B k then
    pure ⟨B, k, R, h.1, h.2⟩
  else
    unless decide (0 ≤ B) do throw "bandwidth: must not be negative"
    let top := Nyquist.rateQ B k
    let need := if k = 0 then "" else s!" It needs a bandwidth of {showShort (R / (2 * k))} Hz, \
      or more bits per symbol (which noise may not allow)"
    throw s!"bit rate: {showShort B} Hz with {k} bits per symbol carries at most \
      {showShort top} bit/s, less than the {showShort R} bit/s claimed{beyondText top R}.{need}"

/-- `verifyNyquist` of a certificate's JSON value. -/
def verifyNyquistOfJson (j : Json) : Except String VerifiedNyquist := do
  let c ← fromJson? (α := NyquistLit) j
  verifyNyquist c

/-- Parse a JSON string and `verifyNyquist` it. -/
def verifyNyquistJson (s : String) : Except String VerifiedNyquist := do
  let j ← Json.parse s
  verifyNyquistOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsNyquist

open Englib.Run Englib.Cert

/-- Checks `nyquist-rate` certificates. -/
def checkNyquist : KindCheck := .json fun j => do
  let V ← verifyNyquistOfJson j
  pure ("rate-fits",
    s!"  ({showShort V.R} bit/s, at most {showShort (Nyquist.rateQ V.B V.k)} bit/s; ",
    ["a noiseless channel: noise limits the number of levels (Shannon)",
      "no coding overhead counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "nyquist-rate", check := checkNyquist }]

end Englib.Cert.Kinds.CommunicationsNyquist

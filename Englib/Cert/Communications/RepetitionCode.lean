/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Repetition

/-!
# Repetition code certificates (JSON)

A `repetition-code` certificate claims that sending each bit three times with a majority vote fails
at most with a probability, never more than one copy alone (`Englib.Communications.Repetition`): the
error is `3 p² − 2 p³`.

```json
{ "kind": "repetition-code", "flip": {...}, "maxError": {...} }
```

Units: probabilities.

## Main definitions

* `Cert.RepetitionCodeLit`, `Cert.VerifiedRepetitionCode`, `Cert.verifyRepetitionCodeJson`.

## Main statements

* `Cert.VerifiedRepetitionCode.error_le`: **the coded bit fails at most with the probability
  claimed**.

## Tags

certificate, JSON, repetition code, majority vote, bit error
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RepetitionCodeLit where
  /-- Must be `"repetition-code"`. -/
  kind : String
  /-- Probability that one copy flips. -/
  flip : RatLit
  /-- Largest error claimed. -/
  maxError : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ p ≤ 1/2` and the error at most the claim. -/
def RepetitionCodeCheck (p e : ℚ) : Prop :=
  0 ≤ p ∧ p ≤ 1 / 2 ∧ Repetition.error p ≤ e

instance (p e : ℚ) : Decidable (RepetitionCodeCheck p e) := by
  unfold RepetitionCodeCheck; infer_instance

/-- A verified `repetition-code` certificate. -/
structure VerifiedRepetitionCode where
  /-- Probability that one copy flips. -/
  p : ℚ
  /-- Largest error claimed. -/
  e : ℚ
  /-- **Proof** of the check. -/
  ok : RepetitionCodeCheck p e

/-- **The coded bit fails at most with the probability claimed**, and never more than one copy. -/
theorem VerifiedRepetitionCode.error_le (V : VerifiedRepetitionCode) :
    Repetition.error V.p ≤ V.e ∧ Repetition.error V.p ≤ V.p :=
  ⟨V.ok.2.2, Repetition.error_le V.ok.1 V.ok.2.1⟩

/-- Validate a raw `repetition-code` certificate. -/
def verifyRepetitionCode (cert : RepetitionCodeLit) : Except String VerifiedRepetitionCode := do
  unless cert.kind = "repetition-code" do
    throw s!"kind: expected \"repetition-code\", got \"{cert.kind}\""
  checkVector "data" #[cert.flip, cert.maxError] 2
  let p := cert.flip.toRat
  let e := cert.maxError.toRat
  if hok : RepetitionCodeCheck p e then
    pure ⟨p, e, hok⟩
  else
    unless decide (0 ≤ p ∧ p ≤ 1 / 2) do throw "flip: must be between 0 and 1/2"
    throw s!"error: {showShort (Repetition.error p)}, above the {showShort e} claimed"

/-- Parse a JSON string and `verifyRepetitionCode` it. -/
def verifyRepetitionCodeJson (s : String) : Except String VerifiedRepetitionCode := do
  let j ← Json.parse s
  let cert ← fromJson? (α := RepetitionCodeLit) j
  verifyRepetitionCode cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsRepetitionCode

open Englib.Run Englib.Cert

/-- Checks `repetition-code` certificates. -/
def checkRepetitionCode : KindCheck := .simple fun contents => do
  let V ← verifyRepetitionCodeJson contents
  pure ("error-ok",
    s!"  (error {showShort (Repetition.error V.p)}; ",
    ["independent flips of the three copies; bursts flip them together",
      "the code costs three times the bandwidth"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "repetition-code", check := checkRepetitionCode }]

end Englib.Cert.Kinds.CommunicationsRepetitionCode

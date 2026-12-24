/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.Parallel.Defs

/-!
# Parallel speed-up certificates (JSON)

An `amdahl-speedup` certificate claims that running a program with a parallel share `p` on `n`
processors speeds it up at least by a given factor (`Englib.Electronics.Parallel`, Amdahl's law):
the speed-up is `1 / ((1 − p) + p / n)`, never above `n` nor above `1 / (1 − p)`.

```json
{ "kind": "amdahl-speedup", "parallel": {...}, "processors": {...}, "minSpeedup": {...} }
```

Units: none.

## Main definitions

* `Cert.AmdahlLit`, `Cert.VerifiedAmdahl`, `Cert.verifyAmdahlJson`.

## Main statements

* `Cert.VerifiedAmdahl.speedup_ge` (in `Englib.Cert.Electronics.Amdahl.Meaning`): **the speed-up is
  at least the claim**.

## Tags

certificate, JSON, Amdahl's law, parallel computing, speed-up
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AmdahlLit where
  /-- Must be `"amdahl-speedup"`. -/
  kind : String
  /-- Share of the work that runs in parallel. -/
  parallel : RatLit
  /-- Number of processors. -/
  processors : RatLit
  /-- Smallest speed-up claimed. -/
  minSpeedup : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ p < 1`, at least one processor and the speed-up at least the claim. -/
def AmdahlCheck (p n s : Rat) : Prop :=
  0 ≤ p ∧ p < 1 ∧ 1 ≤ n ∧ s ≤ Parallel.speedupQ p n

instance (p n s : Rat) : Decidable (AmdahlCheck p n s) := by
  unfold AmdahlCheck; infer_instance

/-- A verified `amdahl-speedup` certificate. -/
structure VerifiedAmdahl where
  /-- Share of the work that runs in parallel. -/
  p : Rat
  /-- Number of processors. -/
  n : Rat
  /-- Smallest speed-up claimed. -/
  s : Rat
  /-- **Proof** of the check. -/
  ok : AmdahlCheck p n s

/-- Validate a raw `amdahl-speedup` certificate. -/
def verifyAmdahl (cert : AmdahlLit) : Except String VerifiedAmdahl := do
  unless cert.kind = "amdahl-speedup" do
    throw s!"kind: expected \"amdahl-speedup\", got \"{cert.kind}\""
  checkVector "data" #[cert.parallel, cert.processors, cert.minSpeedup] 3
  let p := cert.parallel.toRat
  let n := cert.processors.toRat
  let s := cert.minSpeedup.toRat
  if hok : AmdahlCheck p n s then
    pure ⟨p, n, s, hok⟩
  else
    unless decide (0 ≤ p ∧ p < 1) do throw "parallel: must be at least 0 and below 1"
    unless decide (1 ≤ n) do throw "processors: at least one"
    throw s!"speed-up: {showShort (Parallel.speedupQ p n)} on {showShort n} processors, less than \
      the {showShort s} claimed. No number of processors gives more than {showShort (1 / (1 - p))}"

/-- `verifyAmdahl` of a certificate's JSON value. -/
def verifyAmdahlOfJson (j : Json) : Except String VerifiedAmdahl := do
  let cert ← fromJson? (α := AmdahlLit) j
  verifyAmdahl cert

/-- Parse a JSON string and `verifyAmdahl` it. -/
def verifyAmdahlJson (s : String) : Except String VerifiedAmdahl := do
  let j ← Json.parse s
  verifyAmdahlOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsAmdahl

open Englib.Run Englib.Cert

/-- Checks `amdahl-speedup` certificates. -/
def checkAmdahl : KindCheck := .json fun j => do
  let V ← verifyAmdahlOfJson j
  pure ("speedup-ok",
    s!"  (speed-up {showShort (Parallel.speedupQ V.p V.n)}; ",
    ["a fixed problem size and perfect sharing of the parallel part",
      "communication and memory contention lower the real speed-up"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "amdahl-speedup", check := checkAmdahl }]

end Englib.Cert.Kinds.ElectronicsAmdahl

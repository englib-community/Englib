/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Quality

/-!
# Sampling certificates (JSON)

A `sampling` certificate claims that both risks of a sampling plan are small.

```json
{ "kind": "sampling", "size": {}, "allowed": {}, "good": {}, "refuse": {}, "bad": {}, "miss": {} }
```

## Main definitions

* `Cert.SamplingLit`, `Cert.VerifiedSampling`, `Cert.verifySamplingJson`.

## Main statements

* `Cert.VerifiedSampling.risks`: what is proved.

## Implementation notes

Independent parts, large batch. No standard is checked.

## Tags

certificate, JSON, acceptance sampling
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SamplingLit where
  /-- Must be `"sampling"`. -/
  kind : String
  /-- Size of the sample. -/
  size : Nat
  /-- Bad parts still accepted. -/
  allowed : Nat
  /-- Share of bad parts in a good batch. -/
  good : RatLit
  /-- Largest chance to refuse a good batch. -/
  refuse : RatLit
  /-- Share of bad parts in a bad batch. -/
  bad : RatLit
  /-- Largest chance to accept a bad batch. -/
  miss : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified sampling certificate. -/
structure VerifiedSampling where
  /-- The data. -/
  data : Quality.Plan
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **Good batches are rarely refused and bad ones rarely accepted.** -/
theorem VerifiedSampling.risks (V : VerifiedSampling) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p ≤ V.data.good → 1 - Quality.accept V.data.size V.data.allowed p ≤ V.data.refuse) ∧
      (V.data.bad ≤ p → Quality.accept V.data.size V.data.allowed p ≤ V.data.miss) :=
  Quality.Plan.ok V.ok h0 h1

/-- Validate a raw `sampling` certificate. -/
def verifySampling (c : SamplingLit) : Except String VerifiedSampling := do
  unless c.kind = "sampling" do throw s!"kind: expected \"sampling\", got \"{c.kind}\""
  checkVector "data" #[c.good, c.refuse, c.bad, c.miss] 4
  let p : Quality.Plan := ⟨c.size, c.allowed, c.good.toRat, c.refuse.toRat, c.bad.toRat,
    c.miss.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: a share is not between 0 and 1"
    if Quality.accept p.size p.allowed p.good < 1 - p.refuse then
      throw "good batches are refused too often"
    throw "bad batches are accepted too often"

/-- Parse a JSON string and `verifySampling` it. -/
def verifySamplingJson (s : String) : Except String VerifiedSampling := do
  let j ← Json.parse s
  let c ← fromJson? (α := SamplingLit) j
  verifySampling c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingQuality

open Englib.Run Englib.Cert

/-- Checks `sampling` certificates. -/
def checkSampling : KindCheck := .custom fun kind contents report => do
  match verifySamplingJson contents with
  | .ok V =>
    let evidence := ["parts are independent, the batch is large"]
    report true [("kind", kind), ("verdict", "risks-within-limits"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (sample {V.data.size}, {V.data.allowed} bad allowed; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sampling", check := checkSampling }]

end Englib.Cert.Kinds.ManufacturingQuality

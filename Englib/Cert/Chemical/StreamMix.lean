/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Mixing
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-stream mixing certificates (JSON)

A `stream-mix` certificate claims that mixing two streams gives a concentration at most a limit
(`Englib.Chemical.Mixing`): the mix is `(m₁ c₁ + m₂ c₂) / (m₁ + m₂)`, never richer than the richer
stream.

```json
{ "kind": "stream-mix", "flow1": {...}, "concentration1": {...}, "flow2": {...}, "concentration2":
  {...}, "maxConcentration": {...} }
```

Units: one flow unit and one concentration unit.

## Main definitions

* `Cert.StreamMixLit`, `Cert.VerifiedStreamMix`, `Cert.verifyStreamMixJson`.

## Main statements

* `Cert.VerifiedStreamMix.mix_le`: **the mix is at most the concentration claimed**.

## Tags

certificate, JSON, mixing, blending, concentration
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StreamMixLit where
  /-- Must be `"stream-mix"`. -/
  kind : String
  /-- Flow of the first stream. -/
  flow1 : RatLit
  /-- Its concentration. -/
  concentration1 : RatLit
  /-- Flow of the second stream. -/
  flow2 : RatLit
  /-- Its concentration. -/
  concentration2 : RatLit
  /-- Largest concentration claimed. -/
  maxConcentration : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: flows not negative with a positive total, and the mix at most the claim. -/
def StreamMixCheck (m1 c1 m2 c2 cmax : ℚ) : Prop :=
  0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 < m1 + m2 ∧ (m1 * c1 + m2 * c2) / (m1 + m2) ≤ cmax

instance (m1 c1 m2 c2 cmax : ℚ) : Decidable (StreamMixCheck m1 c1 m2 c2 cmax) := by
  unfold StreamMixCheck; infer_instance

/-- A verified `stream-mix` certificate. -/
structure VerifiedStreamMix where
  /-- Flow of the first stream. -/
  m1 : ℚ
  /-- Its concentration. -/
  c1 : ℚ
  /-- Flow of the second stream. -/
  m2 : ℚ
  /-- Its concentration. -/
  c2 : ℚ
  /-- Largest concentration claimed. -/
  cmax : ℚ
  /-- **Proof** of the check. -/
  ok : StreamMixCheck m1 c1 m2 c2 cmax

/-- **The mix is at most the concentration claimed.** -/
theorem VerifiedStreamMix.mix_le (V : VerifiedStreamMix) :
    Mixing.mix ![V.m1, V.m2] ![V.c1, V.c2] ≤ V.cmax := by
  have h := V.ok.2.2.2
  simpa [Mixing.mix, Fin.sum_univ_two] using h

/-- Validate a raw `stream-mix` certificate. -/
def verifyStreamMix (cert : StreamMixLit) : Except String VerifiedStreamMix := do
  unless cert.kind = "stream-mix" do
    throw s!"kind: expected \"stream-mix\", got \"{cert.kind}\""
  checkVector "data" #[cert.flow1, cert.concentration1, cert.flow2, cert.concentration2,
    cert.maxConcentration] 5
  let m1 := cert.flow1.toRat
  let c1 := cert.concentration1.toRat
  let m2 := cert.flow2.toRat
  let c2 := cert.concentration2.toRat
  let cmax := cert.maxConcentration.toRat
  if hok : StreamMixCheck m1 c1 m2 c2 cmax then
    pure ⟨m1, c1, m2, c2, cmax, hok⟩
  else
    unless decide (0 ≤ m1 ∧ 0 ≤ m2) do throw "flow1, flow2: must not be negative"
    unless decide (0 < m1 + m2) do throw "flow1, flow2: the total must be positive"
    let got := (m1 * c1 + m2 * c2) / (m1 + m2)
    throw s!"mix: {showShort got}, above the {showShort cmax} claimed{beyondText got cmax}"

/-- Parse a JSON string and `verifyStreamMix` it. -/
def verifyStreamMixJson (s : String) : Except String VerifiedStreamMix := do
  let j ← Json.parse s
  let cert ← fromJson? (α := StreamMixLit) j
  verifyStreamMix cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalStreamMix

open Englib.Run Englib.Cert

/-- Checks `stream-mix` certificates. -/
def checkStreamMix : KindCheck := .simple fun contents => do
  let V ← verifyStreamMixJson contents
  pure ("mix-ok",
    s!"  (mix {showShort ((V.m1 * V.c1 + V.m2 * V.c2) / (V.m1 + V.m2))}; ",
    ["full mixing, no reaction; flows and concentrations on the same basis (mass or volume)",
      "the limit comes from the permit or specification that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stream-mix", check := checkStreamMix }]

end Englib.Cert.Kinds.ChemicalStreamMix

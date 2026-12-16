/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Imaging

/-!
# Ultrasound echo certificates (JSON)

An `ultrasound-echo` certificate claims that at the flat border of two materials of acoustic
impedances `y` and `z` at most a given share of the ultrasound energy is sent back
(`Englib.Biomedical.Imaging.echo`): `((z − y) / (z + y))²`; the rest passes (`echo_add_pass`).

```json
{ "kind": "ultrasound-echo", "impedance1": {...}, "impedance2": {...}, "maxEcho": {...} }
```

Units: any one unit for both impedances (MRayl, for instance); a fraction.

## Main definitions

* `Cert.EchoLit`, `Cert.VerifiedEcho`, `Cert.verifyEchoJson`.

## Main statements

* `Cert.VerifiedEcho.echo_le`: **at most the share claimed is sent back**.
* `Cert.VerifiedEcho.pass_ge`: at least the rest passes.

## Implementation notes

Model only, **not medical advice**.

## Tags

certificate, JSON, ultrasound, acoustic impedance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EchoLit where
  /-- Must be `"ultrasound-echo"`. -/
  kind : String
  /-- Impedance of the first material. -/
  impedance1 : RatLit
  /-- Impedance of the second material (same unit). -/
  impedance2 : RatLit
  /-- Largest share of the energy claimed sent back. -/
  maxEcho : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive impedances and the echo at most the share claimed. -/
def EchoCheck (y z e : ℚ) : Prop :=
  0 < y ∧ 0 < z ∧ Imaging.echo y z ≤ e

instance (y z e : ℚ) : Decidable (EchoCheck y z e) := by
  unfold EchoCheck; infer_instance

/-- A verified `ultrasound-echo` certificate. -/
structure VerifiedEcho where
  /-- Impedance of the first material. -/
  y : ℚ
  /-- Impedance of the second material (same unit). -/
  z : ℚ
  /-- Largest share of the energy claimed sent back. -/
  e : ℚ
  /-- **Proof** of the check. -/
  ok : EchoCheck y z e

/-- **At most the share claimed is sent back.** -/
theorem VerifiedEcho.echo_le (V : VerifiedEcho) : Imaging.echo V.y V.z ≤ V.e := V.ok.2.2

/-- **At least the rest passes.** -/
theorem VerifiedEcho.pass_ge (V : VerifiedEcho) : 1 - V.e ≤ Imaging.pass V.y V.z := by
  have h := Imaging.echo_add_pass (K := ℚ) (y := V.y) (z := V.z) (by linarith [V.ok.1, V.ok.2.1])
  linarith [V.ok.2.2]

/-- Validate a raw `ultrasound-echo` certificate. -/
def verifyEcho (c : EchoLit) : Except String VerifiedEcho := do
  unless c.kind = "ultrasound-echo" do
    throw s!"kind: expected \"ultrasound-echo\", got \"{c.kind}\""
  checkVector "data" #[c.impedance1, c.impedance2, c.maxEcho] 3
  let y := c.impedance1.toRat
  let z := c.impedance2.toRat
  let e := c.maxEcho.toRat
  if h : EchoCheck y z e then
    pure ⟨y, z, e, h⟩
  else
    unless decide (0 < y ∧ 0 < z) do throw "impedance1, impedance2: must be positive"
    let got := Imaging.echo y z
    throw s!"echo: {showShort (got * 100)}% of the energy is sent back, more than the \
      {showShort (e * 100)}% claimed{beyondText got e}. A matching layer with an impedance near \
      the geometric mean of the two lets more through"

/-- Parse a JSON string and `verifyEcho` it. -/
def verifyEchoJson (s : String) : Except String VerifiedEcho := do
  let j ← Json.parse s
  let c ← fromJson? (α := EchoLit) j
  verifyEcho c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalEcho

open Englib.Run Englib.Cert

/-- Checks `ultrasound-echo` certificates. -/
def checkEcho : KindCheck := .simple fun contents => do
  let V ← verifyEchoJson contents
  pure ("echo-ok",
    s!"  ({showShort (Imaging.echo V.y V.z * 100)}% sent back; ",
    ["waves straight at a flat border",
      "one frequency; absorption not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ultrasound-echo", check := checkEcho }]

end Englib.Cert.Kinds.BiomedicalEcho

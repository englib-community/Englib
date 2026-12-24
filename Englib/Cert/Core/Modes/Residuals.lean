/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.ExplicitStep
public import Englib.Core.Modes.Residual.Defs

/-!
# Certificates: natural frequencies from computed modes (JSON)

A `mode-residuals` certificate gives a sparse model with lumped masses and computed modes:

```json
{ "kind": "mode-residuals",
  "mass": [m₀, ...],
  "stiffness": { "rows": [...], "cols": [...], "values": [...] },
  "modes": [ { "shape": [v₀, ...], "value": μ, "lo": 812.5, "hi": 813.1 } ] }
```

`stiffness` is the upper triangle of the symmetric stiffness matrix, as in `explicit-step`.
Each mode gives a computed shape `v`, a value `μ` (`ω²`, from the solver or the Rayleigh
quotient) and a claimed range `[lo, hi]` in hertz. The checker computes `r = K v − μ M v`
exactly and tests `ModeResidual.nearOk`: some natural frequency lies in `[lo, hi]`.

## Main definitions

* `Cert.ModeResidualsLit`, `Cert.VerifiedModeResiduals`, `Cert.verifyModeResidualsJson`.

## Main statements

* `Cert.VerifiedModeResiduals.near` (in `Englib.Cert.Core.Modes.Residuals.Meaning`).

## Tags

certificate, JSON, natural frequency, eigenvalue, residual, Weinstein bound
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.CentralDiff Englib.ModeResidual

/-- One computed mode and its claimed range. -/
structure ResidualClaimLit where
  /-- The computed shape, one number per unknown. -/
  shape : Array RatLit
  /-- The computed value `μ = ω²`. -/
  value : RatLit
  /-- The claimed range of a natural frequency, in hertz. -/
  lo : RatLit
  /-- Its upper end. -/
  hi : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `mode-residuals` certificate. -/
structure ModeResidualsLit where
  /-- Must be `"mode-residuals"`. -/
  kind : String
  /-- The lumped mass of each unknown. -/
  mass : Array RatLit
  /-- The upper triangle of the stiffness matrix. -/
  stiffness : UpperTripletLit
  /-- The computed modes. -/
  modes : Array ResidualClaimLit
  /-- Name of the model (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `mode-residuals` certificate. -/
structure VerifiedModeResiduals where
  /-- The lumped masses. -/
  mass : Array Rat
  /-- The entries of the stiffness. -/
  entries : List Entry
  /-- **Proof** that the model is well formed. -/
  model : modelOk mass entries = true
  /-- The modes (shape, value, range in hertz), each with the **proof** of its claim. -/
  modes : List {c : Array Rat × Rat × Rat × Rat //
    c.1.size = mass.size ∧ nearOk mass entries c.1 c.2.1 c.2.2.1 c.2.2.2 = true}

/-- Validate a raw `mode-residuals` certificate. -/
def verifyModeResiduals (c : ModeResidualsLit) : Except String VerifiedModeResiduals := do
  unless c.kind = "mode-residuals" do
    throw s!"kind: expected \"mode-residuals\", got \"{c.kind}\""
  let n := c.mass.size
  unless 0 < n do throw "mass: at least one unknown"
  unless 0 < c.modes.size do throw "modes: at least one mode"
  let s := c.stiffness
  unless s.rows.size = s.values.size && s.cols.size = s.values.size do
    throw s!"stiffness: rows, cols and values must have the same length \
      ({s.rows.size}, {s.cols.size}, {s.values.size})"
  let m := c.mass.map RatLit.toRat
  for mi in m, i in [0:n] do
    unless decide (0 < mi) do throw s!"mass[{i}]: a positive mass expected, got {showShort mi}"
  let mut E : Array Entry := Array.mkEmpty s.values.size
  for i in s.rows, j in s.cols, v in s.values, k in [0:s.values.size] do
    unless i < n && j < n do throw s!"stiffness entry {k}: ({i}, {j}) is outside the {n} unknowns"
    unless i ≤ j do
      throw s!"stiffness entry {k}: ({i}, {j}) is below the diagonal; give the upper triangle"
    E := E.push (i, j, v.toRat)
  let entries := E.toList
  if hm : modelOk m entries = true then
    let mut modes : Array {c : Array Rat × Rat × Rat × Rat //
      c.1.size = m.size ∧ nearOk m entries c.1 c.2.1 c.2.2.1 c.2.2.2 = true} := #[]
    for d in c.modes, k in [0:c.modes.size] do
      let v := d.shape.map RatLit.toRat
      let μ := d.value.toRat
      let lo := d.lo.toRat
      let hi := d.hi.toRat
      if h : v.size = m.size ∧ nearOk m entries v μ lo hi = true then
        modes := modes.push ⟨(v, μ, lo, hi), h⟩
      else
        unless v.size = m.size do throw s!"modes[{k}].shape: {n} numbers expected"
        unless decide (0 ≤ lo) && decide (lo ≤ hi) do
          throw s!"modes[{k}]: a range 0 ≤ lo ≤ hi expected"
        let r := residSums m entries v μ
        unless decide (0 < r.2) do throw s!"modes[{k}].shape: all zero"
        -- the range the residual proves, in floating point, for the message
        let δ := Float.sqrt (explicitFloat (r.1 / r.2))
        let f (x : Float) : Float := Float.sqrt (max x 0) / (2 * Float.acos (-1))
        let μf := explicitFloat μ
        throw s!"modes[{k}]: the range [{showShort lo}, {showShort hi}] Hz does not hold what \
          the residual proves: some ω² within {sciText δ} of {sciText μf}, a frequency in about \
          [{sciText (f (μf - δ))}, {sciText (f (μf + δ))}] Hz"
    pure ⟨m, entries, hm, modes.toList⟩
  else throw "internal: model"

/-- `verifyModeResiduals` of a certificate's JSON value. -/
def verifyModeResidualsOfJson (j : Json) : Except String VerifiedModeResiduals := do
  let cert ← fromJson? (α := ModeResidualsLit) j
  verifyModeResiduals cert

/-- Parse a JSON string and `verifyModeResiduals` it. -/
def verifyModeResidualsJson (s : String) : Except String VerifiedModeResiduals := do
  let j ← Json.parse s
  verifyModeResidualsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreModesResiduals

open Englib.Run Englib.Cert

/-- Checks `mode-residuals` certificates. -/
def checkModeResiduals : KindCheck := .json fun j => do
  let V ← verifyModeResidualsOfJson j
  let k := V.modes.length
  let modes := s!"{k} mode{if k == 1 then "" else "s"}"
  pure ("frequencies enclosed",
    s!"  ({modes}; {V.mass.size} unknowns, {V.entries.length} stiffness entries; ",
    ["each range holds some natural frequency, not a numbered one (mode-frequencies proves \
        the number)",
      "the masses and stiffness are those of the model"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mode-residuals", check := checkModeResiduals }]

end Englib.Cert.Kinds.CoreModesResiduals

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Cantilever.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Englib.Core.Elementary.Sqrt.Defs

/-!
# Cantilever frequency certificates (JSON)

A `cantilever-frequency` certificate claims that a beam fixed at one end (an AFM tip, a MEMS
resonator) vibrates at least at a given frequency (`Englib.Nanotechnology.Cantilever`): the
square of its angular frequency is `E t² / (4 a ρ L⁴)`, with `a` the share of the mass that moves
with the tip; the frequency in Hz is that root over `2π`.

```json
{ "kind": "cantilever-frequency", "modulus": {...}, "density": {...}, "massShare": {...}, "width":
  {...}, "thickness": {...}, "length": {...}, "minFrequency": {...} }
```

Units: Pa, kg/m³, no unit, m, m, m, Hz.

## Main definitions

* `Cert.CantileverLit`, `Cert.VerifiedCantilever`, `Cert.verifyCantileverJson`.

## Main statements

* `Cert.VerifiedCantilever.freq_ge`: **the beam vibrates at least at the frequency claimed**.

## Tags

certificate, JSON, cantilever, MEMS, resonance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CantileverLit where
  /-- Must be `"cantilever-frequency"`. -/
  kind : String
  /-- Young's modulus (Pa). -/
  modulus : RatLit
  /-- Density (kg/m³). -/
  density : RatLit
  /-- Share of the mass moving with the tip. -/
  massShare : RatLit
  /-- Width (m). -/
  width : RatLit
  /-- Thickness (m). -/
  thickness : RatLit
  /-- Length (m). -/
  length : RatLit
  /-- Smallest frequency claimed (Hz). -/
  minFrequency : RatLit
  deriving FromJson, ToJson, Repr

/-- An upper bound of `π` (Mathlib's `Real.pi_lt_d6`). -/
def cantileverPiHi : Rat := 3141593 / 1000000

/-- The check: positive data and `(2 π f)²` at most the square of the angular frequency, with
`π` bounded above. -/
def CantileverCheck (E ρ a w t L fmin : Rat) : Prop :=
  0 < E ∧ 0 < ρ ∧ 0 < a ∧ 0 < w ∧ 0 < t ∧ 0 < L ∧ 0 ≤ fmin ∧
    (2 * cantileverPiHi * fmin) ^ 2 ≤ Cantilever.freqSqQ E ρ a w t L

instance (E ρ a w t L fmin : Rat) : Decidable (CantileverCheck E ρ a w t L fmin) := by
  unfold CantileverCheck; infer_instance

/-- A verified `cantilever-frequency` certificate. -/
structure VerifiedCantilever where
  /-- Young's modulus (Pa). -/
  E : Rat
  /-- Density (kg/m³). -/
  ρ : Rat
  /-- Share of the mass moving with the tip. -/
  a : Rat
  /-- Width (m). -/
  w : Rat
  /-- Thickness (m). -/
  t : Rat
  /-- Length (m). -/
  L : Rat
  /-- Smallest frequency claimed (Hz). -/
  fmin : Rat
  /-- **Proof** of the check. -/
  ok : CantileverCheck E ρ a w t L fmin

/-- **The beam vibrates at least at the frequency claimed**: `(2 π f)²` is at most the square
of its angular frequency. -/
theorem VerifiedCantilever.freq_ge (V : VerifiedCantilever) :
    (2 * Real.pi * V.fmin) ^ 2 ≤ (Cantilever.freqSqQ V.E V.ρ V.a V.w V.t V.L : Rat) := by
  obtain ⟨-, -, -, -, -, -, hf, h⟩ := V.ok
  have hpi : Real.pi ≤ (cantileverPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [cantileverPiHi]; push_cast; linarith
  have hf' : (0 : ℝ) ≤ V.fmin := by exact_mod_cast hf
  have h' : (((2 * cantileverPiHi * V.fmin) ^ 2 : Rat) : ℝ) ≤
      (Cantilever.freqSqQ V.E V.ρ V.a V.w V.t V.L : Rat) := by exact_mod_cast h
  refine le_trans ?_ h'
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by gcongr) 2

/-- Validate a raw `cantilever-frequency` certificate. -/
def verifyCantilever (c : CantileverLit) : Except String VerifiedCantilever := do
  unless c.kind = "cantilever-frequency" do
    throw s!"kind: expected \"cantilever-frequency\", got \"{c.kind}\""
  checkVector "data" #[c.modulus, c.density, c.massShare, c.width, c.thickness, c.length,
    c.minFrequency] 7
  let E := c.modulus.toRat
  let ρ := c.density.toRat
  let a := c.massShare.toRat
  let w := c.width.toRat
  let t := c.thickness.toRat
  let L := c.length.toRat
  let fmin := c.minFrequency.toRat
  if h : CantileverCheck E ρ a w t L fmin then
    pure ⟨E, ρ, a, w, t, L, fmin, h⟩
  else
    unless decide (0 < E ∧ 0 < ρ ∧ 0 < a ∧ 0 < w ∧ 0 < t ∧ 0 < L) do
      throw "modulus, density, massShare, width, thickness, length: must be positive"
    unless decide (0 ≤ fmin) do throw "minFrequency: must not be negative"
    let w2 := Cantilever.freqSqQ E ρ a w t L
    let f := SqrtBounds.hi w2 / (2 * (3141592 / 1000000 : Rat))
    throw s!"frequency: the beam vibrates at about {showShort (f / 1000)} kHz or less, below the \
      {showShort (fmin / 1000)} kHz claimed. A shorter beam (frequency as 1/L²) or a thicker one \
      raises it"

/-- Parse a JSON string and `verifyCantilever` it. -/
def verifyCantileverJson (s : String) : Except String VerifiedCantilever := do
  let j ← Json.parse s
  let c ← fromJson? (α := CantileverLit) j
  verifyCantilever c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyCantilever

open Englib.Run Englib.Cert

/-- Checks `cantilever-frequency` certificates. -/
def checkCantilever : KindCheck := .simple fun contents => do
  let V ← verifyCantileverJson contents
  pure ("frequency-ok",
    s!"  (ω² = {showShort (Cantilever.freqSqQ V.E V.ρ V.a V.w V.t V.L)} rad²/s²; ",
    ["a simple beam fixed at one end; the share of moving mass given",
      "air, surface forces and quantum effects not included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cantilever-frequency", check := checkCantilever }]

end Englib.Cert.Kinds.NanotechnologyCantilever

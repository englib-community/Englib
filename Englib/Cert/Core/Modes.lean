/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Defs
public import Englib.Cert.Core.Structure.Buckling

/-!
# Certificates: natural frequencies kept out of bands

```json
{ "kind": "frequency-bands",
  "K": [[...]], "M": [[...]],
  "above": 5,
  "bands": [ [24, 26], ... ] }
```

`K` is the stiffness matrix and `M` the mass matrix (consistent units, for example N/m and kg).
`above` (optional) and `bands` (optional) are frequencies in hertz. The checker proves, with exact
fractions, that every natural frequency of `K φ = λ M φ` is above `above` and lies in none of the
bands (`Englib.Core.Modes`). Nothing else is needed from the program: the checker computes the
inverse of `M` and the `LDLᵀ` factorisations itself, and checks them exactly.

## Main definitions

* `Cert.FrequencyBandsLit`, `Cert.VerifiedFrequencyBands`, `Cert.verifyFrequencyBandsJson`.

## Main statements

* `Cert.VerifiedFrequencyBands.out_of_bands` (in `Meaning`): **no real mode has its frequency in
  a band**.
* `Cert.VerifiedFrequencyBands.above_ok` (in `Meaning`): **every real mode has its frequency
  above `above`**.

## Tags

certificate, JSON, vibration, natural frequency, resonance, eigenvalue, LDL
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FrequencyBandsLit where
  /-- Must be `"frequency-bands"`. -/
  kind : String
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Every frequency must be above this (hertz, optional). -/
  above : Option RatLit := none
  /-- Bands `[low, high]` (hertz) that must hold no frequency. -/
  bands : Array (Array RatLit) := #[]
  deriving ToJson

instance : FromJson FrequencyBandsLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", K := ← j.getObjValAs? _ "K"
           M := ← j.getObjValAs? _ "M", above := ← getOpt j "above" none
           bands := ← getOpt j "bands" #[] }

/-- The matrix `A` has an exact `LDLᵀ` factorisation with positive pivots (computed here). -/
def ldlOk {n : Nat} (A : Fin n → Fin n → Rat) : Bool :=
  let (l, d) := ldlCompute n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  decide (Stability.LDLCertQ A (fun i j => (l.getD i #[]).getD j 0) fun i => d.getD i 0)

/-- `Z M = I`, checked entry by entry. -/
def invOk {n : Nat} (Z M : Fin n → Fin n → Rat) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (MatQ.mul Z M i j = MatQ.one i j)

/-- The band matrix `K Z K − (a + b) K + a b M`, each entry computed once (`MatQ.memo`). -/
@[macro_inline]
def bandMat {n : Nat} (K M Z : Fin n → Fin n → Rat) (a b : Rat) : Fin n → Fin n → Rat :=
  MatQ.memo (MatQ.add (MatQ.sub (MatQ.mul (MatQ.memo (MatQ.mul K Z)) K) (MatQ.smul (a + b) K))
    (MatQ.smul (a * b) M))

/-- `K − σ M`, each entry computed once (`MatQ.memo`). -/
@[macro_inline]
def shiftMat {n : Nat} (K M : Fin n → Fin n → Rat) (σ : Rat) : Fin n → Fin n → Rat :=
  MatQ.memo (MatQ.sub K (MatQ.smul σ M))

/-- `λ` bounds of a band `[fa, fb]` in hertz: `(2 piLo fa)²` and `(2 piHi fb)²`. -/
def bandLam (fa fb : Rat) : Rat × Rat := ((2 * Modes.piLo * fa) ^ 2, (2 * Modes.piHi * fb) ^ 2)

/-- **A mode with `λ < 0` is not a vibration**: the structure buckles or a support is missing, and
the motion grows like `e^(√−λ t)`. Its "frequency" `√λ / 2π` would be the made-up value 0. The
checks of frequencies refuse a model with a mode that grows faster than this rate (hertz, for
`√−λ / 2π`).
A free structure has modes with `λ = 0`, which rounding of `K` can make slightly negative: this
limit leaves room for that. A choice of this library. -/
def slowGrowth : Rat := 1 / 10

/-- No mode grows faster than `slowGrowth` allows: `K + (2 piHi slowGrowth)² M` is positive
definite. -/
def steadyOk {n : Nat} (K M : Fin n → Fin n → Rat) : Bool :=
  ldlOk (shiftMat K M (-(2 * Modes.piHi * slowGrowth) ^ 2))

/-- The message for a model that fails `steadyOk`. -/
def unsteady : String := "K has a negative direction: the structure is unstable (it buckles, or a \
  support is missing), so its lowest modes grow instead of vibrating and have no frequency"

/-- A verified certificate. -/
structure VerifiedFrequencyBands where
  /-- Size. -/
  n : Nat
  /-- Stiffness. -/
  K : Fin n → Fin n → Rat
  /-- Mass. -/
  M : Fin n → Fin n → Rat
  /-- Exact inverse of the mass matrix. -/
  Z : Fin n → Fin n → Rat
  /-- Lowest frequency claimed (hertz), if any. -/
  above : Option Rat
  /-- Bands (hertz). -/
  bands : List (Rat × Rat)
  /-- **Proof**: `Z M = I`. -/
  hZ : invOk Z M = true
  /-- **Proof**: `M` is positive definite. -/
  hM : ldlOk M = true
  /-- **Proof**: `K − σ M` is positive definite, with `σ = (2 piHi f₀)²`. -/
  hA : ∀ f0, above = some f0 → ldlOk (shiftMat K M ((2 * Modes.piHi * f0) ^ 2)) = true
  /-- **Proof**: every band matrix is positive definite, and the bands are in order. -/
  hB : ∀ fab ∈ bands, 0 ≤ fab.1 ∧ fab.1 ≤ fab.2 ∧
    ldlOk (bandMat K M Z (bandLam fab.1 fab.2).1 (bandLam fab.1 fab.2).2) = true
  /-- **Proof**, when no lower limit is given: no mode is unstable (`steadyOk`). With a lower limit,
  `hA` already shows it. -/
  hSteady : above = none → steadyOk K M = true

/-- Validate a raw `frequency-bands` certificate. -/
def verifyFrequencyBands (c : FrequencyBandsLit) : Except String VerifiedFrequencyBands := do
  unless c.kind = "frequency-bands" do
    throw s!"kind: expected \"frequency-bands\", got \"{c.kind}\""
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  if c.above.isNone then needSome "above, bands" "claim" c.bands.size
  checkMatrix "K" c.K n n
  checkMatrix "M" c.M n n
  let K : Fin n → Fin n → Rat := fun i j => entry c.K i j
  let M : Fin n → Fin n → Rat := fun i j => entry c.M i j
  unless ldlOk M do throw "M is not positive definite (every mass matrix must be)"
  let zA ← match invertQ? ((Array.range n).map fun i => (Array.range n).map fun j => entry c.M i j)
    with
    | some z => pure z
    | none => throw "M has no inverse"
  let Z : Fin n → Fin n → Rat := fun i j => (zA.getD i #[]).getD j 0
  unless invOk Z M do throw "the inverse of M is not exact"
  let above ← match c.above with
    | some f => do
      checkVector "above" #[f] 1
      unless decide (0 ≤ f.toRat) do throw "above: must be at least 0"
      unless ldlOk (shiftMat K M ((2 * Modes.piHi * f.toRat) ^ 2)) do
        throw s!"some natural frequency may be at or below {showDec f.toRat 6} Hz"
      pure (some f.toRat)
    | none => pure none
  let mut bands : List (Rat × Rat) := []
  for b in c.bands, i in [0:c.bands.size] do
    checkVector s!"bands[{i}]" b 2
    let fa := b[0]!.toRat
    let fb := b[1]!.toRat
    unless decide (0 ≤ fa ∧ fa ≤ fb) do throw s!"bands[{i}]: need 0 ≤ low ≤ high"
    unless ldlOk (bandMat K M Z (bandLam fa fb).1 (bandLam fa fb).2) do
      throw s!"some natural frequency may lie in the band [{showDec fa 6}, {showDecUp fb 6}] Hz"
    bands := bands ++ [(fa, fb)]
  if hst : above = none → steadyOk K M = true then
  if h : invOk Z M = true ∧ ldlOk M = true ∧
      (∀ f0, above = some f0 → ldlOk (shiftMat K M ((2 * Modes.piHi * f0) ^ 2)) = true) ∧
      (∀ fab ∈ bands, 0 ≤ fab.1 ∧ fab.1 ≤ fab.2 ∧
        ldlOk (bandMat K M Z (bandLam fab.1 fab.2).1 (bandLam fab.1 fab.2).2) = true) then
    return ⟨n, K, M, Z, above, bands, h.1, h.2.1, h.2.2.1, h.2.2.2, hst⟩
  else
    throw "the check failed"
  else throw unsteady

/-- `verifyFrequencyBands` of a certificate's JSON value. -/
def verifyFrequencyBandsOfJson (j : Json) : Except String VerifiedFrequencyBands := do
  let c ← fromJson? (α := FrequencyBandsLit) j
  verifyFrequencyBands c

/-- Parse a JSON string and `verifyFrequencyBands` it. -/
def verifyFrequencyBandsJson (s : String) : Except String VerifiedFrequencyBands := do
  let j ← Json.parse s
  verifyFrequencyBandsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreModes

open Englib.Run Englib.Cert

/-- Checks `frequency-bands` certificates. -/
def checkFrequencyBands : KindCheck := .json fun j => do
  let V ← verifyFrequencyBandsOfJson j
  let above := match V.above with
    | some f => s!"every natural frequency is above {showDec f 6} Hz"
    | none => "no lower limit asked"
  let bands := V.bands.map fun (a, b) => s!"[{showDec a 6}, {showDecUp b 6}]"
  pure ("frequencies-out-of-bands",
    s!"  ({above}{if bands.isEmpty then "" else
      s!"; none lies in {", ".intercalate bands} Hz"}; ",
    ["K and M are the right model of the structure (stiffness, mass, supports)",
      "the bands cover every exciting frequency, with margins",
      "damping and nonlinear effects are not included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frequency-bands", check := checkFrequencyBands }]

end Englib.Cert.Kinds.CoreModes

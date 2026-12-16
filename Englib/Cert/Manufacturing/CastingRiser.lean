/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Casting

/-!
# Casting riser certificates (JSON)

A `casting-riser` certificate claims that a riser freezes after the casting it feeds, with a margin
(`Englib.Manufacturing.Casting`, Chvorinov's rule): the freezing time is `B M²` with the modulus `M
= V / A` (volume over cooling area), so the riser's modulus must be at least a factor above the
casting's.

```json
{ "kind": "casting-riser", "castingVolume": {...}, "castingArea": {...}, "riserVolume": {...},
  "riserArea": {...}, "factor": {...} }
```

Units: one length unit (volumes in its cube, areas in its square); the factor has none.

## Main definitions

* `Cert.CastingRiserLit`, `Cert.VerifiedCastingRiser`, `Cert.verifyCastingRiserJson`.

## Main statements

* `Cert.VerifiedCastingRiser.later`: **the riser freezes after the casting**.

## Tags

certificate, JSON, casting, riser, Chvorinov, solidification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CastingRiserLit where
  /-- Must be `"casting-riser"`. -/
  kind : String
  /-- Volume of the casting. -/
  castingVolume : RatLit
  /-- Cooling area of the casting. -/
  castingArea : RatLit
  /-- Volume of the riser. -/
  riserVolume : RatLit
  /-- Cooling area of the riser. -/
  riserArea : RatLit
  /-- Smallest ratio of moduli asked (often 1.2), from the method that applies. -/
  factor : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data, a factor at least 1, and `M_riser ≥ f M_casting`. -/
def CastingRiserCheck (Vc Ac Vr Ar f : ℚ) : Prop :=
  0 < Ac ∧ 0 < Ar ∧ 0 ≤ Vc ∧ 1 ≤ f ∧ f * Casting.modulus Vc Ac ≤ Casting.modulus Vr Ar

instance (Vc Ac Vr Ar f : ℚ) : Decidable (CastingRiserCheck Vc Ac Vr Ar f) := by
  unfold CastingRiserCheck; infer_instance

/-- A verified `casting-riser` certificate. -/
structure VerifiedCastingRiser where
  /-- Volume of the casting. -/
  Vc : ℚ
  /-- Cooling area of the casting. -/
  Ac : ℚ
  /-- Volume of the riser. -/
  Vr : ℚ
  /-- Cooling area of the riser. -/
  Ar : ℚ
  /-- Smallest ratio of moduli asked (often 1.2), from the method that applies. -/
  f : ℚ
  /-- **Proof** of the check. -/
  ok : CastingRiserCheck Vc Ac Vr Ar f

/-- **The riser freezes after the casting**, for any mould constant `B ≥ 0`. -/
theorem VerifiedCastingRiser.later (V : VerifiedCastingRiser) {B : ℚ} (hB : 0 ≤ B) :
    Casting.time B (Casting.modulus V.Vc V.Ac) ≤ Casting.time B (Casting.modulus V.Vr V.Ar) := by
  obtain ⟨hA, -, hV, hf, h⟩ := V.ok
  have hM : 0 ≤ Casting.modulus V.Vc V.Ac := div_nonneg hV hA.le
  refine Casting.time_mono hB hM (le_trans ?_ h)
  nlinarith

/-- Validate a raw `casting-riser` certificate. -/
def verifyCastingRiser (cert : CastingRiserLit) : Except String VerifiedCastingRiser := do
  unless cert.kind = "casting-riser" do
    throw s!"kind: expected \"casting-riser\", got \"{cert.kind}\""
  checkVector "data" #[cert.castingVolume, cert.castingArea, cert.riserVolume, cert.riserArea,
    cert.factor] 5
  let Vc := cert.castingVolume.toRat
  let Ac := cert.castingArea.toRat
  let Vr := cert.riserVolume.toRat
  let Ar := cert.riserArea.toRat
  let f := cert.factor.toRat
  if hok : CastingRiserCheck Vc Ac Vr Ar f then
    pure ⟨Vc, Ac, Vr, Ar, f, hok⟩
  else
    unless decide (0 < Ac ∧ 0 < Ar) do throw "castingArea, riserArea: must be positive"
    unless decide (0 ≤ Vc) do throw "castingVolume: must not be negative"
    unless decide (1 ≤ f) do throw "factor: must be at least 1"
    throw s!"riser: modulus {showShort (Casting.modulus Vr Ar)}, below {showShort f} times the \
      casting's {showShort (Casting.modulus Vc Ac)}"

/-- Parse a JSON string and `verifyCastingRiser` it. -/
def verifyCastingRiserJson (s : String) : Except String VerifiedCastingRiser := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CastingRiserLit) j
  verifyCastingRiser cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingCastingRiser

open Englib.Run Englib.Cert

/-- Checks `casting-riser` certificates. -/
def checkCastingRiser : KindCheck := .simple fun contents => do
  let V ← verifyCastingRiserJson contents
  pure ("riser-ok",
    s!"  (moduli {showShort (Casting.modulus V.Vc V.Ac)} and " ++
      s!"{showShort (Casting.modulus V.Vr V.Ar)}; ",
    ["Chvorinov's rule with the same mould constant for casting and riser",
      "the riser also needs enough metal and a path to the casting: other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "casting-riser", check := checkCastingRiser }]

end Englib.Cert.Kinds.ManufacturingCastingRiser

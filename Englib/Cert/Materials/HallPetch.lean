/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt
public import Englib.Materials.GrainSize

/-!
# Hall–Petch yield strength certificates (JSON)

A `hall-petch` certificate claims that a metal with a grain size yields at least at a stress, and so
does any finer-grained one (`Englib.Materials.GrainSize`, Hall–Petch): `σ = σ₀ + k / √d`, with the
square root bounded exactly.

```json
{ "kind": "hall-petch", "friction": {...}, "coefficient": {...}, "grain": {...}, "minYield": {...}
  }
```

Units: MPa, MPa·√m, m (or MPa·√mm with mm).

## Main definitions

* `Cert.HallPetchLit`, `Cert.VerifiedHallPetch`, `Cert.verifyHallPetchJson`.

## Main statements

* `Cert.VerifiedHallPetch.yield_ge`: **the metal yields at least at the stress claimed**, and so
  does any finer grain.

## Tags

certificate, JSON, Hall-Petch, grain size, yield strength
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HallPetchLit where
  /-- Must be `"hall-petch"`. -/
  kind : String
  /-- Friction stress σ₀ (MPa). -/
  friction : RatLit
  /-- Hall–Petch coefficient. -/
  coefficient : RatLit
  /-- Grain size. -/
  grain : RatLit
  /-- Smallest yield stress claimed (MPa). -/
  minYield : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive grain size, the square root boxed and the stress at least the claim. -/
def HallPetchCheck (s0 k d smin : ℚ) : Prop :=
  0 ≤ k ∧ 0 < d ∧ SqrtBounds.Box d (SqrtBounds.lo d) (SqrtBounds.hi d) ∧
    smin ≤ s0 + k / SqrtBounds.hi d

instance (s0 k d smin : ℚ) : Decidable (HallPetchCheck s0 k d smin) := by
  unfold HallPetchCheck; infer_instance

/-- A verified `hall-petch` certificate. -/
structure VerifiedHallPetch where
  /-- Friction stress σ₀ (MPa). -/
  s0 : ℚ
  /-- Hall–Petch coefficient. -/
  k : ℚ
  /-- Grain size. -/
  d : ℚ
  /-- Smallest yield stress claimed (MPa). -/
  smin : ℚ
  /-- **Proof** of the check. -/
  ok : HallPetchCheck s0 k d smin

/-- **The metal yields at least at the stress claimed**, and so does any finer grain. -/
theorem VerifiedHallPetch.yield_ge (V : VerifiedHallPetch) {d' : ℝ} (hd' : 0 < d')
    (h : d' ≤ V.d) : (V.smin : ℝ) ≤ GrainSize.yieldStress V.s0 V.k d' := by
  obtain ⟨hk, hd, b, hle⟩ := V.ok
  have u := SqrtBounds.le_hi b
  have hk' : (0 : ℝ) ≤ V.k := by exact_mod_cast hk
  have hs : 0 < √(V.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have key : (V.k : ℝ) / (SqrtBounds.hi V.d : ℝ) ≤ V.k / √(V.d : ℝ) :=
    div_le_div_of_nonneg_left hk' hs u
  have h2 : ((V.smin : ℚ) : ℝ) ≤ ((V.s0 + V.k / SqrtBounds.hi V.d : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : (V.smin : ℝ) ≤ GrainSize.yieldStress V.s0 V.k V.d := by
    unfold GrainSize.yieldStress
    linarith
  exact h3.trans (GrainSize.yieldStress_anti hk' hd' h)

/-- Validate a raw `hall-petch` certificate. -/
def verifyHallPetch (cert : HallPetchLit) : Except String VerifiedHallPetch := do
  unless cert.kind = "hall-petch" do
    throw s!"kind: expected \"hall-petch\", got \"{cert.kind}\""
  checkVector "data" #[cert.friction, cert.coefficient, cert.grain, cert.minYield] 4
  let s0 := cert.friction.toRat
  let k := cert.coefficient.toRat
  let d := cert.grain.toRat
  let smin := cert.minYield.toRat
  if hok : HallPetchCheck s0 k d smin then
    pure ⟨s0, k, d, smin, hok⟩
  else
    unless decide (0 ≤ k) do throw "coefficient: must not be negative"
    unless decide (0 < d) do throw "grain: must be positive"
    throw s!"yield: about {showShort (s0 + k / SqrtBounds.hi d)} MPa, less than the \
      {showShort smin} MPa claimed. Finer grains raise it"

/-- Parse a JSON string and `verifyHallPetch` it. -/
def verifyHallPetchJson (s : String) : Except String VerifiedHallPetch := do
  let j ← Json.parse s
  let cert ← fromJson? (α := HallPetchLit) j
  verifyHallPetch cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsHallPetch

open Englib.Run Englib.Cert

/-- Checks `hall-petch` certificates. -/
def checkHallPetch : KindCheck := .simple fun contents => do
  let V ← verifyHallPetchJson contents
  pure ("yield-ok",
    s!"  (σ ≥ {showShort (V.s0 + V.k / SqrtBounds.hi V.d)} MPa; ",
    ["σ₀ and k fitted for this alloy and temper; the law fails for nanometre grains",
      "the mean grain size measured by the method the constants were fitted with"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hall-petch", check := checkHallPetch }]

end Englib.Cert.Kinds.MaterialsHallPetch

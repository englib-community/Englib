/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.Transfer
public import Englib.Core.Elementary.Sqrt

/-!
# Orbit transfer certificates (JSON)

An `orbit-transfer` certificate claims that the two-burn (Hohmann) transfer between two round
orbits around one planet needs at most a given push (`Englib.Aerospace.Transfer.deltaV`), so
that a spacecraft with that much `Δv` left can make it:

```json
{ "kind": "orbit-transfer", "mu": {...}, "r1": {...}, "r2": {...}, "budget": {...} }
```

Units: m³/s² (gravity parameter `μ = G M` of the planet), m (radii from the planet's centre),
m/s.

## Main definitions

* `Cert.TransferLit`, `Cert.VerifiedTransfer`, `Cert.verifyTransferJson`.

## Main statements

* `Cert.VerifiedTransfer.deltaV_le`: **the transfer needs at most the push claimed**.

## Tags

certificate, JSON, orbit, Hohmann transfer, delta-v
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TransferLit where
  /-- Must be `"orbit-transfer"`. -/
  kind : String
  /-- Gravity parameter of the planet (m³/s²). -/
  mu : RatLit
  /-- Radius of the starting orbit (m). -/
  r1 : RatLit
  /-- Radius of the final orbit (m), above `r1`. -/
  r2 : RatLit
  /-- Push available, `Δv` (m/s). -/
  budget : RatLit
  deriving FromJson, ToJson, Repr

/-- The squares of the four speeds: round orbit `r1`, low point, round orbit `r2`, high point. -/
def transferSquares (μ r R : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (μ / r, 2 * μ * R / (r * (r + R)), μ / R, 2 * μ * r / (R * (r + R)))

/-- An upper bound of the push, from the hints. -/
def transferHi (μ r R : ℚ) : ℚ :=
  let (a, b, c, d) := transferSquares μ r R
  (SqrtBounds.hi b - SqrtBounds.lo a) + (SqrtBounds.hi c - SqrtBounds.lo d)

/-- The check: positive data, `r1 < r2`, the four square-root bounds, and the upper bound of the
push at most the budget. -/
def TransferCheck (μ r R b : ℚ) : Prop :=
  let (a, l, c, d) := transferSquares μ r R
  0 < μ ∧ 0 < r ∧ r < R ∧
    SqrtBounds.Box a (SqrtBounds.lo a) (SqrtBounds.hi a) ∧
    SqrtBounds.Box l (SqrtBounds.lo l) (SqrtBounds.hi l) ∧
    SqrtBounds.Box c (SqrtBounds.lo c) (SqrtBounds.hi c) ∧
    SqrtBounds.Box d (SqrtBounds.lo d) (SqrtBounds.hi d) ∧
    transferHi μ r R ≤ b

instance (μ r R b : ℚ) : Decidable (TransferCheck μ r R b) := by
  unfold TransferCheck; infer_instance

/-- A verified `orbit-transfer` certificate. -/
structure VerifiedTransfer where
  /-- Gravity parameter (m³/s²). -/
  μ : ℚ
  /-- Starting radius (m). -/
  r : ℚ
  /-- Final radius (m). -/
  R : ℚ
  /-- Push available (m/s). -/
  budget : ℚ
  /-- **Proof** of the check. -/
  ok : TransferCheck μ r R budget

/-- **The transfer needs at most the push claimed**: `Δv ≤ budget`. -/
theorem VerifiedTransfer.deltaV_le (V : VerifiedTransfer) :
    Transfer.deltaV V.μ V.r V.R ≤ V.budget := by
  obtain ⟨-, -, -, ba, bl, bc, bd, hb⟩ := V.ok
  have ea := SqrtBounds.lo_le ba
  have el := SqrtBounds.le_hi bl
  have ec := SqrtBounds.le_hi bc
  have ed := SqrtBounds.lo_le bd
  have hb' : ((transferHi V.μ V.r V.R : ℚ) : ℝ) ≤ V.budget := by exact_mod_cast hb
  simp only [transferHi, transferSquares] at hb' ea el ec ed
  simp only [Transfer.deltaV, Transfer.lowSpeed, Transfer.circular, Transfer.highSpeed]
  push_cast at hb' ea el ec ed ⊢
  linarith

/-- Validate a raw `orbit-transfer` certificate. -/
def verifyTransfer (c : TransferLit) : Except String VerifiedTransfer := do
  unless c.kind = "orbit-transfer" do
    throw s!"kind: expected \"orbit-transfer\", got \"{c.kind}\""
  checkVector "data" #[c.mu, c.r1, c.r2, c.budget] 4
  let μ := c.mu.toRat
  let r := c.r1.toRat
  let R := c.r2.toRat
  let b := c.budget.toRat
  if h : TransferCheck μ r R b then
    pure ⟨μ, r, R, b, h⟩
  else
    unless decide (0 < μ ∧ 0 < r) do throw "mu, r1: must be positive"
    unless decide (r < R) do
      throw s!"r2: the final orbit ({showShort R} m) must be above the starting one \
        ({showShort r} m); for a lower orbit, swap them (the push is the same)"
    let hi := transferHi μ r R
    throw s!"push: the transfer needs up to {showShort hi} m/s, more than the \
      {showShort b} m/s available{beyondText hi b}"

/-- Parse a JSON string and `verifyTransfer` it. -/
def verifyTransferJson (s : String) : Except String VerifiedTransfer := do
  let j ← Json.parse s
  let c ← fromJson? (α := TransferLit) j
  verifyTransfer c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceTransfer

open Englib.Run Englib.Cert

/-- Checks `orbit-transfer` certificates. -/
def checkTransfer : KindCheck := .simple fun contents => do
  let V ← verifyTransferJson contents
  pure ("transfer-ok",
    s!"  (push at most {showShort (transferHi V.μ V.r V.R)} m/s, " ++
      s!"{showShort V.budget} m/s available; ",
    ["one round planet, two short pushes in the direction of flight",
      "gravity and steering losses, plane changes and margins, not included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "orbit-transfer", check := checkTransfer }]

end Englib.Cert.Kinds.AerospaceTransfer

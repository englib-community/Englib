/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Helmert
public import Englib.Core.Elementary.Sqrt

/-!
# Helmert transformation certificates (JSON)

A `helmert-fit` certificate claims that a plane Helmert (similarity) transformation maps control
points of one coordinate system onto their known coordinates in another within a tolerance
(`Englib.Geomatic.Helmert`): `(x, y) ↦ (p x − q y + tx, q x + p y + ty)`, scale `√(p² + q²)`:

```json
{ "kind": "helmert-fit", "p": {...}, "q": {...}, "tx": {...}, "ty": {...},
  "sourceX": [...], "sourceY": [...], "targetX": [...], "targetY": [...],
  "tolerance": {...} }
```

Units: m for the coordinates, the shifts and the tolerance; `p`, `q` have no unit.

## Main definitions

* `Cert.HelmertLit`, `Cert.VerifiedHelmert`, `Cert.verifyHelmertJson`.

## Main statements

* `Cert.VerifiedHelmert.residual_le`: **every control point lands within the tolerance of its
  known coordinates**.
* `Cert.VerifiedHelmert.distSq_scale`: distances are all multiplied by the same scale.

## Tags

certificate, JSON, Helmert, similarity transformation, coordinates, control points
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HelmertLit where
  /-- Must be `"helmert-fit"`. -/
  kind : String
  /-- Parameter `p` (scale times the cosine of the rotation). -/
  p : RatLit
  /-- Parameter `q` (scale times the sine of the rotation). -/
  q : RatLit
  /-- Shift in `x` (m). -/
  tx : RatLit
  /-- Shift in `y` (m). -/
  ty : RatLit
  /-- `x` of the control points in the first system (m). -/
  sourceX : Array RatLit
  /-- `y` in the first system (m). -/
  sourceY : Array RatLit
  /-- `x` in the second system (m). -/
  targetX : Array RatLit
  /-- `y` in the second system (m). -/
  targetY : Array RatLit
  /-- Largest distance allowed between a point transformed and its known position (m). -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: every squared residual at most the tolerance squared. -/
def HelmertCheck {n : ℕ} (p q tx ty : ℚ) (u v : Fin n → ℚ × ℚ) (tol : ℚ) : Prop :=
  0 ≤ tol ∧ ∀ i, Helmert.distSq (Helmert.transform p q tx ty (u i)) (v i) ≤ tol ^ 2

instance {n : ℕ} (p q tx ty : ℚ) (u v : Fin n → ℚ × ℚ) (tol : ℚ) :
    Decidable (HelmertCheck p q tx ty u v tol) := by
  unfold HelmertCheck; infer_instance

/-- A verified `helmert-fit` certificate. -/
structure VerifiedHelmert where
  /-- Number of control points. -/
  n : ℕ
  /-- Parameter `p`. -/
  p : ℚ
  /-- Parameter `q`. -/
  q : ℚ
  /-- Shift in `x` (m). -/
  tx : ℚ
  /-- Shift in `y` (m). -/
  ty : ℚ
  /-- Points in the first system. -/
  u : Fin n → ℚ × ℚ
  /-- Points in the second system. -/
  v : Fin n → ℚ × ℚ
  /-- Tolerance (m). -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : HelmertCheck p q tx ty u v tol

/-- **Every control point lands within the tolerance** (squared distances, so no root is
needed). -/
theorem VerifiedHelmert.residual_le (V : VerifiedHelmert) (i : Fin V.n) :
    Helmert.distSq (Helmert.transform V.p V.q V.tx V.ty (V.u i)) (V.v i) ≤ V.tol ^ 2 :=
  V.ok.2 i

/-- **Distances are all multiplied by the same scale** `√(p² + q²)` (any two points). -/
theorem VerifiedHelmert.distSq_scale (V : VerifiedHelmert) (a b : ℚ × ℚ) :
    Helmert.distSq (Helmert.transform V.p V.q V.tx V.ty a)
      (Helmert.transform V.p V.q V.tx V.ty b) = (V.p ^ 2 + V.q ^ 2) * Helmert.distSq a b :=
  Helmert.distSq_transform _ _ _ _ _ _

/-- Validate a raw `helmert-fit` certificate. -/
def verifyHelmert (c : HelmertLit) : Except String VerifiedHelmert := do
  unless c.kind = "helmert-fit" do throw s!"kind: expected \"helmert-fit\", got \"{c.kind}\""
  let n := c.sourceX.size
  if n = 0 then throw "sourceX: no control point given"
  checkVector "sourceX" c.sourceX n
  checkVector "sourceY" c.sourceY n
  checkVector "targetX" c.targetX n
  checkVector "targetY" c.targetY n
  checkVector "parameters" #[c.p, c.q, c.tx, c.ty, c.tolerance] 5
  let u : Fin n → ℚ × ℚ := fun i => (vecEntry c.sourceX i, vecEntry c.sourceY i)
  let v : Fin n → ℚ × ℚ := fun i => (vecEntry c.targetX i, vecEntry c.targetY i)
  let p := c.p.toRat
  let q := c.q.toRat
  let tx := c.tx.toRat
  let ty := c.ty.toRat
  let tol := c.tolerance.toRat
  if h : HelmertCheck p q tx ty u v tol then pure ⟨n, p, q, tx, ty, u, v, tol, h⟩
  else
    unless decide (0 ≤ tol) do throw "tolerance: must not be negative"
    let bad := (List.finRange n).filter fun i =>
      decide (tol ^ 2 < Helmert.distSq (Helmert.transform p q tx ty (u i)) (v i))
    let worst := bad.foldl (fun acc i =>
      max acc (Helmert.distSq (Helmert.transform p q tx ty (u i)) (v i))) 0
    throw s!"residuals: {bad.length} of {n} control points land farther than \
      {showShort tol} m from their known position (points {bad.map (·.val + 1)}; the worst \
      at about {showShort (SqrtBounds.lo worst)} m). A blunder in one point, or parameters \
      fitted to other points"

/-- Parse a JSON string and `verifyHelmert` it. -/
def verifyHelmertJson (s : String) : Except String VerifiedHelmert := do
  let j ← Json.parse s
  let c ← fromJson? (α := HelmertLit) j
  verifyHelmert c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticHelmert

open Englib.Run Englib.Cert

/-- Checks `helmert-fit` certificates. -/
def checkHelmert : KindCheck := .simple fun contents => do
  let V ← verifyHelmertJson contents
  pure ("fit-ok",
    s!"  ({V.n} control points within {showShort V.tol} m; ",
    ["a plane similarity transformation: no distortion between the systems",
      "the control points' known coordinates exact"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "helmert-fit", check := checkHelmert }]

end Englib.Cert.Kinds.GeomaticHelmert

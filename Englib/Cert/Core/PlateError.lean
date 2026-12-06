/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Hypercircle2
import Englib.Cert.Basic

/-!
# Certificates: the error of a finite element solution on a rectangular plate

```json
{ "kind": "plate-error",
  "a": {"num": 50, "den": 1},
  "f": [[{"num": 200000, "den": 1}]],
  "x": [ ... ], "y": [ ... ],
  "uh": [[ <polynomial>, ... ], ...], "sx": [[ ... ]], "sy": [[ ... ]],
  "tol": {"num": 3, "den": 1000} }
```

The model is `−a (∂²u/∂x² + ∂²u/∂y²) = f(x, y)` on the rectangle `[x₀, x_N] × [y₀, y_M]`, with
`u = 0` on its edges (steady heat in a plate, a membrane, torsion). A polynomial in `x` and `y` is
a list of rows: row `k` holds the coefficients of `xᵏ y⁰, xᵏ y¹, …`. `x` and `y` are the grid
lines. `uh[i][j]` is the finite element solution on cell `[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁]`, and
`sx[i][j]`, `sy[i][j]` a balanced flux built by the producer.

The checker tests with exact fractions that `uh` is continuous and 0 on the edges, that the flux
balances the load exactly in every cell, and that its normal part is continuous across edges.
Then it proves that for **every** exact solution `u` (with continuous second derivatives), the
energy of the error `Σ ∫ a |∇u − ∇u_h|²` is at most `tol²` (`Englib.Core.Hypercircle2`).

## Main definitions

* `Cert.PlateErrorLit`, `Cert.VerifiedPlateError`, `Cert.verifyPlateErrorJson`.

## Main statements

* `Cert.VerifiedPlateError.energy_le`: **the energy of the error is at most `tol²`**.

## Tags

certificate, JSON, finite elements, error bound, a posteriori, Prager–Synge, plate, Poisson
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PlateErrorLit where
  /-- Must be `"plate-error"`. -/
  kind : String
  /-- Coefficient of `−Δu`. -/
  a : RatLit
  /-- The load, a polynomial in `x` and `y`. -/
  f : Array (Array RatLit)
  /-- Grid lines along `x`, increasing. -/
  x : Array RatLit
  /-- Grid lines along `y`, increasing. -/
  y : Array RatLit
  /-- The finite element solution, one polynomial per cell, `uh[i][j]`. -/
  uh : Array (Array (Array (Array RatLit)))
  /-- First part of the balanced flux, per cell. -/
  sx : Array (Array (Array (Array RatLit)))
  /-- Second part of the balanced flux, per cell. -/
  sy : Array (Array (Array (Array RatLit)))
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  deriving FromJson, ToJson

/-- A polynomial in `x` and `y` from its JSON rows. -/
def poly2Of (p : Array (Array RatLit)) : List (List ℚ) :=
  (p.map fun r => (r.map RatLit.toRat).toList).toList

/-- The polynomial of cell `(i, j)`; `[]` (zero) outside the grid. -/
def cellPoly (A : Array (Array (Array (Array RatLit)))) (i j : ℕ) : List (List ℚ) :=
  poly2Of ((A.getD i #[]).getD j #[])

/-- The plate described by a certificate. -/
def plateOf (c : PlateErrorLit) : Hypercircle2.Plate :=
  ⟨c.a.toRat, poly2Of c.f, c.x.size - 1, c.y.size - 1, fun i => (c.x.getD i ⟨0, 1⟩).toRat,
    fun j => (c.y.getD j ⟨0, 1⟩).toRat, cellPoly c.uh, cellPoly c.sx, cellPoly c.sy⟩

/-- A checked certificate. -/
structure VerifiedPlateError where
  /-- The plate. -/
  P : Hypercircle2.Plate
  /-- The bound on the energy norm of the error. -/
  tol : ℚ
  /-- **Proof**: the checks of `Hypercircle2.Plate.ok`. -/
  ok : P.ok = true
  /-- **Proof**: `η² ≤ tol²`. -/
  bound : P.eta2 ≤ tol ^ 2

/-- **The energy of the error is at most `tol²`**: for every exact solution `u` (with continuous
second derivatives on the plate, `Hypercircle2.Plate.Sol`), `Σ ∫ a |∇u − ∇u_h|² ≤ tol²` over the
cells. -/
theorem VerifiedPlateError.energy_le (V : VerifiedPlateError) (S : V.P.Sol) :
    ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M, S.energy i j ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le (Hypercircle2.Plate.facts V.ok)).trans (by exact_mod_cast V.bound)

/-- A square root of `q ≥ 0`, rounded up to 9 decimals (for messages only). -/
def plateSqrtUp (q : ℚ) : ℚ := ((Nat.sqrt (q * 10 ^ 18).ceil.toNat + 1 : ℕ) : ℚ) / 10 ^ 9

/-- Validate a raw `plate-error` certificate. -/
def verifyPlateError (c : PlateErrorLit) : Except String VerifiedPlateError := do
  unless c.kind = "plate-error" do throw s!"kind: expected \"plate-error\", got \"{c.kind}\""
  checkVector "a" #[c.a] 1
  checkVector "tol" #[c.tol] 1
  checkVector "x" c.x c.x.size
  checkVector "y" c.y c.y.size
  for r in c.f, k in [0:c.f.size] do checkVector s!"f[{k}]" r r.size
  if c.x.size < 2 then throw "x: need at least two grid lines"
  if c.y.size < 2 then throw "y: need at least two grid lines"
  let N := c.x.size - 1
  let M := c.y.size - 1
  for (nm, A) in [("uh", c.uh), ("sx", c.sx), ("sy", c.sy)] do
    unless A.size = N do throw s!"{nm}: need {N} columns of cells, got {A.size}"
    for col in A, i in [0:N] do
      unless col.size = M do throw s!"{nm}[{i}]: need {M} cells, got {col.size}"
      for p in col, j in [0:M] do
        for r in p, k in [0:p.size] do checkVector s!"{nm}[{i}][{j}][{k}]" r r.size
  let P := plateOf c
  let tol := c.tol.toRat
  unless decide (0 < P.a) do throw "a: must be above 0"
  unless decide (0 < tol) do throw "tol: must be above 0"
  for i in [0:N] do
    unless decide (P.x i < P.x (i + 1)) do throw "x: must increase"
  for j in [0:M] do
    unless decide (P.y j < P.y (j + 1)) do throw "y: must increase"
  for i in [0:N] do
    for j in [0:M] do
      unless Poly2.isZero (Poly2.add (Poly2.add (Poly2.dx (P.sx i j)) (Poly2.dy (P.sy i j))) P.f)
        do throw s!"cell ({i}, {j}): the flux does not balance the load (∂sx/∂x + ∂sy/∂y + f ≠ 0)"
      unless P.cellOk i j do
        throw s!"cell ({i}, {j}): uh is not continuous or not 0 on the edges, or the normal \
          flux jumps across an edge"
  unless P.ok do throw "the check failed"
  let e2 := P.eta2
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : P.ok = true ∧ P.eta2 ≤ tol ^ 2 then
    return ⟨P, tol, h.1, h.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyPlateError` it. -/
def verifyPlateErrorJson (s : String) : Except String VerifiedPlateError := do
  let j ← Json.parse s
  let c ← fromJson? (α := PlateErrorLit) j
  verifyPlateError c

end Englib.Cert

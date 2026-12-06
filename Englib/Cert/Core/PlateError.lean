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
  "g": [[{"num": 20, "den": 1}]], "insulated": ["left"],
  "tol": {"num": 3, "den": 1000} }
```

The model is `−a (∂²u/∂x² + ∂²u/∂y²) + c u = f(x, y)` on the rectangle
`[x₀, x_N] × [y₀, y_M]`: steady heat in a plate, a membrane, torsion (`c = 0`), or one-group
neutron diffusion with a source (`c > 0`). `a`, `c` and `f` are the same everywhere, or are given
per cell in `aCells`, `cCells`, `fCells` for a plate of several materials. The edges named in
`insulated` (`"left"`, `"right"`, `"bottom"`, `"top"`) have no flow across them; the others are
held at `u = g`, a polynomial (0 if `g` is left out). A polynomial in `x` and `y` is
a list of rows: row `k` holds the coefficients of `xᵏ y⁰, xᵏ y¹, …`. `x` and `y` are the grid
lines. `uh[i][j]` is the finite element solution on cell `[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁]`, and
`sx[i][j]`, `sy[i][j]` a balanced flux built by the producer.

The checker tests with exact fractions that `uh` is continuous and equals `g` on the held edges,
that the flux balances the load exactly in every cell, and that its normal part is continuous
across inner edges and 0 on insulated ones.
Then it proves that for **every** exact solution `u`, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (`Englib.Core.Hypercircle2`). The
solution must be smooth inside each cell, with the same value and the same flow `a ∂u/∂n` on
both sides of every cell edge.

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
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
  /-- `a` per cell, `aCells[i][j]`, for plates of several materials (replaces `a`). -/
  aCells : Option (Array (Array RatLit)) := none
  /-- `c` per cell (replaces `c`). -/
  cCells : Option (Array (Array RatLit)) := none
  /-- The load per cell (replaces `f`). -/
  fCells : Option (Array (Array (Array (Array RatLit)))) := none
  /-- The value of `u` on the held edges (0 if left out). -/
  g : Option (Array (Array RatLit)) := none
  /-- The insulated edges, among `"left"`, `"right"`, `"bottom"`, `"top"` (none if left out). -/
  insulated : Option (Array String) := none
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
  let ins := c.insulated.getD #[]
  let a : ℕ → ℕ → ℚ := match c.aCells with
    | some A => fun i j => ((A.getD i #[]).getD j ⟨0, 1⟩).toRat
    | none => fun _ _ => c.a.toRat
  let cc : ℕ → ℕ → ℚ := match c.cCells with
    | some A => fun i j => ((A.getD i #[]).getD j ⟨0, 1⟩).toRat
    | none => fun _ _ => (c.c.getD ⟨0, 1⟩).toRat
  let f : ℕ → ℕ → List (List ℚ) := match c.fCells with
    | some F => cellPoly F
    | none => fun _ _ => poly2Of c.f
  ⟨a, f, c.x.size - 1, c.y.size - 1, fun i => (c.x.getD i ⟨0, 1⟩).toRat,
    fun j => (c.y.getD j ⟨0, 1⟩).toRat, cellPoly c.uh, cellPoly c.sx, cellPoly c.sy,
    poly2Of (c.g.getD #[]), ins.contains "left", ins.contains "right", ins.contains "bottom",
    ins.contains "top", cc⟩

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

/-- **The energy of the error is at most `tol²`**: for every exact solution `u` (smooth inside
each cell, with the same value and flow on both sides of every cell edge, `u = g` on the held
edges and no flow across the insulated ones: `Hypercircle2.Plate.Sol`),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the cells. -/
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
  for r in c.g.getD #[], k in [0:(c.g.getD #[]).size] do checkVector s!"g[{k}]" r r.size
  for nm in c.insulated.getD #[] do
    unless ["left", "right", "bottom", "top"].contains nm do
      throw s!"insulated: unknown edge \"{nm}\" (use left, right, bottom, top)"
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
  for (nm, A) in [("aCells", c.aCells), ("cCells", c.cCells)] do
    if let some A := A then
      unless A.size = N do throw s!"{nm}: need {N} columns of cells, got {A.size}"
      for col in A, i in [0:N] do
        checkVector s!"{nm}[{i}]" col M
  if let some F := c.fCells then
    unless F.size = N do throw s!"fCells: need {N} columns of cells, got {F.size}"
    for col in F, i in [0:N] do
      unless col.size = M do throw s!"fCells[{i}]: need {M} cells, got {col.size}"
      for p in col, j in [0:M] do
        for r in p, k in [0:p.size] do checkVector s!"fCells[{i}][{j}][{k}]" r r.size
  let P := plateOf c
  let tol := c.tol.toRat
  for i in [0:N] do
    for j in [0:M] do
      unless decide (0 < P.a i j) do throw s!"a: must be above 0 (cell ({i}, {j}))"
      unless decide (0 ≤ P.c i j) do throw s!"c: must be at least 0 (cell ({i}, {j}))"
  unless decide (0 < tol) do throw "tol: must be above 0"
  for i in [0:N] do
    unless decide (P.x i < P.x (i + 1)) do throw "x: must increase"
  for j in [0:M] do
    unless decide (P.y j < P.y (j + 1)) do throw "y: must increase"
  for i in [0:N] do
    for j in [0:M] do
      unless Poly2.isZero (Poly2.add (Poly2.add (Poly2.add (Poly2.dx (P.sx i j))
          (Poly2.dy (P.sy i j))) (P.f i j)) (Poly2.smul (-P.c i j) (P.uh i j))) do
        throw s!"cell ({i}, {j}): the flux does not balance the load \
          (∂sx/∂x + ∂sy/∂y ≠ c uh − f)"
      unless P.cellOk i j do
        throw s!"cell ({i}, {j}): uh is not continuous or differs from g on a held edge, or \
          the normal flux jumps across an edge or is not 0 on an insulated one"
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

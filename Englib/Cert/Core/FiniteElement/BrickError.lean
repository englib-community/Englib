/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Brick
public import Englib.Cert.Core.FiniteElement.PlateError

/-!
# Certificates: the error of a finite element solution on a solid made of bricks

```json
{ "kind": "brick-error",
  "a": {"num": 50, "den": 1},
  "f": [[[{"num": 1000, "den": 1}]]],
  "x": [ ... ], "y": [ ... ], "z": [ ... ],
  "uh": [[[ <polynomial>, ... ], ...], ...], "sx": ..., "sy": ..., "sz": ...,
  "insulated": ["zMin"],
  "tol": {"num": 3, "den": 1000} }
```

The model is `−a (∂²u/∂x² + ∂²u/∂y² + ∂²u/∂z²) + c u = f(x, y, z)` in the box
`[x₀, x_N] × [y₀, y_M] × [z₀, z_K]`, or in the bricks of it that are part of the solid: steady
heat in a block, one-group neutron diffusion with a source (`c > 0`), the pressure in a porous
medium. `a`, `c` and `f` are the same everywhere, or are given per brick in `aCells`, `cCells`,
`fCells`.

A polynomial in `x`, `y`, `z` is a list over the powers of `x`; entry `n` is a polynomial in `y`
and `z` (rows: row `m` holds the coefficients of `yᵐ z⁰, yᵐ z¹, …`) multiplied by `xⁿ`. `x`, `y`,
`z` are the grid planes. `uh[i][j][k]` is the finite element solution in brick
`[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁] × [zₖ, zₖ₊₁]`, and `sx`, `sy`, `sz` a balanced flux built by the producer.

The outer faces named in `insulated` (`"xMin"`, `"xMax"`, `"yMin"`, `"yMax"`, `"zMin"`,
`"zMax"`) have no flow across them; the others are held at `u = g`, a polynomial (0 if `g` is
left out). `cells[i][j][k]` says which bricks are part of the solid (all if left out).
`insulatedX[i][j][k]` (the face on the plane `x = xᵢ` at `(j, k)`), `insulatedY`, `insulatedZ`
say face by face which faces are insulated; they matter only on the boundary of the solid.

The checker tests with exact fractions that `uh` is continuous and equals `g` on the held faces,
that the flux balances the load exactly in every brick, and that its normal part is continuous
across inner faces and 0 on insulated ones. Then it proves that for **every** exact solution `u`,
the energy of the error `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²`
(`Englib.Core.FiniteElement.Brick`). The solution must be smooth inside each brick, with the same
value and the same flow `a ∂u/∂n` on both sides of every face; its slope may blow up along the edges
and at the corners of the bricks, but more slowly than `1/ρ` (`ρ` the distance to them).

## Main definitions

* `Cert.BrickErrorLit`, `Cert.VerifiedBrickError`, `Cert.verifyBrickErrorJson`.

## Main statements

* `Cert.VerifiedBrickError.energy_le`: **the energy of the error is at most `tol²`**.

## Tags

certificate, JSON, finite elements, error bound, a posteriori, Prager–Synge, 3D, Poisson
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A polynomial in `x`, `y`, `z` as JSON. -/
abbrev Poly3Lit := Array (Array (Array RatLit))

/-- One value per brick, `A[i][j][k]`. -/
abbrev Bricks (α : Type) := Array (Array (Array α))

/-- Raw (untrusted) certificate. -/
structure BrickErrorLit where
  /-- Must be `"brick-error"`. -/
  kind : String
  /-- Coefficient of `−Δu`. -/
  a : RatLit
  /-- The load, a polynomial in `x`, `y`, `z`. -/
  f : Poly3Lit
  /-- Grid planes along `x`, increasing. -/
  x : Array RatLit
  /-- Grid planes along `y`, increasing. -/
  y : Array RatLit
  /-- Grid planes along `z`, increasing. -/
  z : Array RatLit
  /-- The finite element solution, one polynomial per brick, `uh[i][j][k]`. -/
  uh : Bricks Poly3Lit
  /-- First part of the balanced flux, per brick. -/
  sx : Bricks Poly3Lit
  /-- Second part of the balanced flux, per brick. -/
  sy : Bricks Poly3Lit
  /-- Third part of the balanced flux, per brick. -/
  sz : Bricks Poly3Lit
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
  /-- `a` per brick, `aCells[i][j][k]`, for solids of several materials (replaces `a`). -/
  aCells : Option (Bricks RatLit) := none
  /-- `c` per brick (replaces `c`). -/
  cCells : Option (Bricks RatLit) := none
  /-- The load per brick (replaces `f`). -/
  fCells : Option (Bricks Poly3Lit) := none
  /-- The value of `u` on the held faces (0 if left out). -/
  g : Option Poly3Lit := none
  /-- The insulated outer faces, among `"xMin"`, `"xMax"`, `"yMin"`, `"yMax"`, `"zMin"`,
  `"zMax"` (none if left out). -/
  insulated : Option (Array String) := none
  /-- Which bricks are part of the solid, `cells[i][j][k]` (all if left out). -/
  cells : Option (Bricks Bool) := none
  /-- Per face on the plane `x = x i` at `(j, k)`: insulated (replaces `insulated`). -/
  insulatedX : Option (Bricks Bool) := none
  /-- Per face on the plane `y = y j` at `(i, k)`: insulated. -/
  insulatedY : Option (Bricks Bool) := none
  /-- Per face on the plane `z = z k` at `(i, j)`: insulated. -/
  insulatedZ : Option (Bricks Bool) := none
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  deriving FromJson, ToJson

/-- A polynomial in `x`, `y`, `z` from its JSON form. -/
def poly3Of (p : Poly3Lit) : List (List (List ℚ)) := (p.map poly2Of).toList

/-- The entry of brick `(i, j, k)`, or `d` outside the grid. -/
def brickAt {α : Type} (A : Bricks α) (d : α) (i j k : ℕ) : α :=
  ((A.getD i #[]).getD j #[]).getD k d

/-- The solid described by a certificate. -/
def brickOf (c : BrickErrorLit) : Hypercircle3.Brick :=
  let ins := c.insulated.getD #[]
  let N := c.x.size - 1
  let M := c.y.size - 1
  let K := c.z.size - 1
  let side (lo hi : String) (n t : ℕ) : Bool := (t == 0 && ins.contains lo) ||
    (t == n && ins.contains hi)
  let flag (A : Option (Bricks Bool)) (d : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
    match A with
    | some A => brickAt A false
    | none => d
  let num (A : Option (Bricks RatLit)) (d : RatLit) : ℕ → ℕ → ℕ → ℚ := match A with
    | some A => fun i j k => (brickAt A ⟨0, 1⟩ i j k).toRat
    | none => fun _ _ _ => d.toRat
  let pol (A : Bricks Poly3Lit) (i j k : ℕ) : List (List (List ℚ)) := poly3Of (brickAt A #[] i j k)
  { a := num c.aCells c.a, c := num c.cCells (c.c.getD ⟨0, 1⟩), f := match c.fCells with
      | some F => pol F
      | none => fun _ _ _ => poly3Of c.f,
    N := N, M := M, K := K, x := fun i => (c.x.getD i ⟨0, 1⟩).toRat,
    y := fun j => (c.y.getD j ⟨0, 1⟩).toRat, z := fun k => (c.z.getD k ⟨0, 1⟩).toRat,
    uh := pol c.uh, sx := pol c.sx, sy := pol c.sy, sz := pol c.sz,
    g := poly3Of (c.g.getD #[]), inside := flag c.cells fun _ _ _ => true,
    insX := flag c.insulatedX fun i _ _ => side "xMin" "xMax" N i,
    insY := flag c.insulatedY fun _ j _ => side "yMin" "yMax" M j,
    insZ := flag c.insulatedZ fun _ _ k => side "zMin" "zMax" K k }

/-- A checked certificate. -/
structure VerifiedBrickError where
  /-- The solid. -/
  P : Hypercircle3.Brick
  /-- The bound on the energy norm of the error. -/
  tol : ℚ
  /-- **Proof**: the checks of `Hypercircle3.Brick.ok`. -/
  ok : P.ok = true
  /-- **Proof**: `η² ≤ tol²`. -/
  bound : P.eta2 ≤ tol ^ 2

/-- **The energy of the error is at most `tol²`**: for every exact solution `u`
(`Hypercircle3.Brick.Sol`: smooth inside each brick, with the same value and flow on both sides
of every face, `u = g` on the held faces and no flow across the insulated ones; the slope may
blow up along edges, more slowly than `1/ρ`),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the bricks of the solid. -/
theorem VerifiedBrickError.energy_le (V : VerifiedBrickError) (S : V.P.Sol) :
    ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M, ∑ k ∈ Finset.range V.P.K,
      (if V.P.inside i j k then S.energy i j k else 0) ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le (Hypercircle3.Brick.facts V.ok)).trans (by exact_mod_cast V.bound)

/-- Check that `A` has `n × m × l` entries, each checked by `each`. -/
def checkBricks {α : Type} (nm : String) (A : Bricks α) (n m l : ℕ)
    (each : String → α → Except String Unit) : Except String Unit := do
  unless A.size = n do throw s!"{nm}: need {n} layers along x, got {A.size}"
  for B in A, i in [0:n] do
    unless B.size = m do throw s!"{nm}[{i}]: need {m} rows along y, got {B.size}"
    for C in B, j in [0:m] do
      unless C.size = l do throw s!"{nm}[{i}][{j}]: need {l} entries along z, got {C.size}"
      for e in C, k in [0:l] do each s!"{nm}[{i}][{j}][{k}]" e

/-- Check the fractions of a polynomial in `x`, `y`, `z`. -/
def checkPoly3 (nm : String) (p : Poly3Lit) : Except String Unit := do
  for q in p, n in [0:p.size] do
    for r in q, m in [0:q.size] do checkVector s!"{nm}[{n}][{m}]" r r.size

/-- Validate a raw `brick-error` certificate. -/
def verifyBrickError (c : BrickErrorLit) : Except String VerifiedBrickError := do
  unless c.kind = "brick-error" do throw s!"kind: expected \"brick-error\", got \"{c.kind}\""
  checkVector "a" #[c.a] 1
  checkVector "tol" #[c.tol] 1
  checkVector "x" c.x c.x.size
  checkVector "y" c.y c.y.size
  checkVector "z" c.z c.z.size
  checkPoly3 "f" c.f
  checkPoly3 "g" (c.g.getD #[])
  for nm in c.insulated.getD #[] do
    unless ["xMin", "xMax", "yMin", "yMax", "zMin", "zMax"].contains nm do
      throw s!"insulated: unknown face \"{nm}\" (use xMin, xMax, yMin, yMax, zMin, zMax)"
  if c.x.size < 2 then throw "x: need at least two grid planes"
  if c.y.size < 2 then throw "y: need at least two grid planes"
  if c.z.size < 2 then throw "z: need at least two grid planes"
  let N := c.x.size - 1
  let M := c.y.size - 1
  let K := c.z.size - 1
  for (nm, A) in [("uh", c.uh), ("sx", c.sx), ("sy", c.sy), ("sz", c.sz)] do
    checkBricks nm A N M K checkPoly3
  for (nm, A) in [("aCells", c.aCells), ("cCells", c.cCells)] do
    if let some A := A then checkBricks nm A N M K fun s r => checkVector s #[r] 1
  if let some F := c.fCells then checkBricks "fCells" F N M K checkPoly3
  for (nm, A, n, m, l) in [("cells", c.cells, N, M, K), ("insulatedX", c.insulatedX, N + 1, M, K),
      ("insulatedY", c.insulatedY, N, M + 1, K), ("insulatedZ", c.insulatedZ, N, M, K + 1)] do
    if let some A := A then checkBricks nm A n m l fun _ _ => pure ()
  let P := brickOf c
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  for i in [0:N] do
    unless decide (P.x i < P.x (i + 1)) do throw "x: must increase"
  for j in [0:M] do
    unless decide (P.y j < P.y (j + 1)) do throw "y: must increase"
  for k in [0:K] do
    unless decide (P.z k < P.z (k + 1)) do throw "z: must increase"
  for i in [0:N] do
    for j in [0:M] do
      for k in [0:K] do
        unless P.inside i j k do continue
        unless decide (0 < P.a i j k) do throw s!"a: must be above 0 (brick ({i}, {j}, {k}))"
        unless decide (0 ≤ P.c i j k) do throw s!"c: must be at least 0 (brick ({i}, {j}, {k}))"
        unless Poly3.isZero (Poly3.add (Poly3.add (Poly3.add (Poly3.add
            (Poly3.dx (P.sx i j k)) (Poly3.dy (P.sy i j k))) (Poly3.dz (P.sz i j k)))
            (P.f i j k)) (Poly3.smul (-P.c i j k) (P.uh i j k))) do
          throw s!"brick ({i}, {j}, {k}): the flux does not balance the load \
            (∂sx/∂x + ∂sy/∂y + ∂sz/∂z ≠ c uh − f)"
        unless P.cellOk i j k do
          throw s!"brick ({i}, {j}, {k}): uh is not continuous or differs from g on a held \
            face, or the normal flux jumps across a face or is not 0 on an insulated one"
  unless (List.range N).any fun i => (List.range M).any fun j => (List.range K).any fun k =>
      P.inside i j k do
    throw "cells: no brick is part of the solid"
  unless P.ok do throw "the check failed"
  let e2 := P.eta2
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : P.ok = true ∧ P.eta2 ≤ tol ^ 2 then
    return ⟨P, tol, h.1, h.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyBrickError` it. -/
def verifyBrickErrorJson (s : String) : Except String VerifiedBrickError := do
  let j ← Json.parse s
  let c ← fromJson? (α := BrickErrorLit) j
  verifyBrickError c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreBrickError

open Englib.Run Englib.Cert

/-- Checks `brick-error` certificates. -/
def checkBrickError : KindCheck := .simple fun contents => do
  let V ← verifyBrickErrorJson contents
  pure ("error-bounded",
    s!"  (the energy of the error of every exact solution, \
      Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²), is at most {showDecUp V.tol 9}², \
      on {V.P.N} × {V.P.M} × {V.P.K} bricks); ",
    ["the equation -a Δu + c u = f, its constants, its load and its face conditions are the \
        right model",
      "the exact solution is smooth inside each brick (continuous second derivatives), with \
        the same value and flow on both sides of each face; its slope may grow without limit \
        along edges and at corners, but more slowly than 1/distance",
      "the bound is on the energy of the error, not on the error at each point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "brick-error", check := checkBrickError }]

end Englib.Cert.Kinds.CoreBrickError

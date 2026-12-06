/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.HypercircleTri
import Englib.Cert.Core.PlateError
import Std.Data.HashMap

/-!
# Certificates: the error of a finite element solution on a mesh of triangles

```json
{ "kind": "tri-error",
  "nodes": [[{"num": 0, "den": 1}, {"num": 0, "den": 1}], ...],
  "triangles": [[0, 1, 2], ...],
  "a": {"num": 1, "den": 1},
  "f": [[{"num": 1, "den": 1}]],
  "uh": [ <polynomial>, ... ], "sx": [ ... ], "sy": [ ... ],
  "fixed": [[0, 0], ...], "insulated": [[3, 2], ...],
  "tol": {"num": 3, "den": 1000} }
```

The model is `−div (a ∇u) + c u = f(x, y)` on a region made of triangles: steady heat in a
plate, one-group neutron diffusion with a source (`c > 0`), the pressure in a porous medium, the
twist of a bar (Prandtl stress function). `a`, `c` and `f` are the same everywhere, or are given
per triangle in `aCells`, `cCells`, `fCells`.

`nodes` are the corner points `(x, y)`. Each entry of `triangles` gives the three corners of a
triangle, counterclockwise. Side `i` of a triangle goes from its corner `i` to the next one
(`0 → 1`, `1 → 2`, `2 → 0`). A side that two triangles share must have the same two corners in
both, in opposite order. Every other side is on the edge of the region and must be listed in
`fixed` (`u = g` there, a polynomial, 0 if `g` is left out) or in `insulated` (nothing flows
across it), as a pair `[triangle, side]`.

A polynomial in `x` and `y` is a list of rows: row `n` holds the coefficients of `xⁿ y⁰`,
`xⁿ y¹`, …. `uh[k]` is the finite element solution on triangle `k`, and `sx[k]`, `sy[k]` a
balanced flux built by the producer.

The checker tests with exact fractions that `uh` is the same on both sides of every shared side
and equals `g` on the fixed sides, that the flux balances the load exactly in every triangle, and
that its flow across a side is the same seen from both triangles and is 0 across insulated sides.
Then it proves that for **every** solution `u` of the model (in the usual weak sense), the energy
of the error `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²`
(`Englib.Core.HypercircleTri`). The slope of `u` may blow up near corners, as it does at the
inner corner of an L-shaped region.

## Main definitions

* `Cert.TriErrorLit`, `Cert.VerifiedTriError`, `Cert.verifyTriErrorJson`.

## Main statements

* `Cert.VerifiedTriError.energy_le`: **the energy of the error is at most `tol²`**.

## Tags

certificate, JSON, finite elements, triangles, error bound, a posteriori, Prager–Synge, Poisson
-/

open Lean

namespace Englib.Cert

/-- A polynomial in `x` and `y` as JSON rows. -/
abbrev Poly2Lit := Array (Array RatLit)

/-- Raw (untrusted) certificate. -/
structure TriErrorLit where
  /-- Must be `"tri-error"`. -/
  kind : String
  /-- The corner points, `[x, y]`. -/
  nodes : Array (Array RatLit)
  /-- The triangles: three indices into `nodes`, counterclockwise. -/
  triangles : Array (Array Nat)
  /-- Coefficient `a` of `−div (a ∇u)`. -/
  a : RatLit
  /-- The load, a polynomial in `x` and `y`. -/
  f : Poly2Lit
  /-- The finite element solution, one polynomial per triangle. -/
  uh : Array Poly2Lit
  /-- First part of the balanced flux, per triangle. -/
  sx : Array Poly2Lit
  /-- Second part of the balanced flux, per triangle. -/
  sy : Array Poly2Lit
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
  /-- `a` per triangle (replaces `a`). -/
  aCells : Option (Array RatLit) := none
  /-- `c` per triangle (replaces `c`). -/
  cCells : Option (Array RatLit) := none
  /-- The load per triangle (replaces `f`). -/
  fCells : Option (Array Poly2Lit) := none
  /-- The value of `u` on the fixed sides (0 if left out). -/
  g : Option Poly2Lit := none
  /-- The fixed sides, as `[triangle, side]`. -/
  fixed : Option (Array (Array Nat)) := none
  /-- The insulated sides, as `[triangle, side]`. -/
  insulated : Option (Array (Array Nat)) := none
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  deriving FromJson, ToJson

/-- Node index of corner `i` of triangle `k` (0 if missing). -/
def triNode (c : TriErrorLit) (k i : ℕ) : ℕ := (c.triangles.getD k #[]).getD i 0

/-- For each side `(k, i)`, the side of another triangle with the same corners in opposite
order, if there is one. -/
def triNeighbours (c : TriErrorLit) : Std.HashMap (ℕ × ℕ) (ℕ × ℕ) := Id.run do
  let mut bySide : Std.HashMap (ℕ × ℕ) (ℕ × ℕ) := {}
  for k in [0:c.triangles.size] do
    for i in [0:3] do
      bySide := bySide.insert (triNode c k i, triNode c k (HyperTri.nx i)) (k, i)
  let mut nb : Std.HashMap (ℕ × ℕ) (ℕ × ℕ) := {}
  for k in [0:c.triangles.size] do
    for i in [0:3] do
      if let some s := bySide.get? (triNode c k (HyperTri.nx i), triNode c k i) then
        nb := nb.insert (k, i) s
  return nb

/-- The mesh described by a certificate. -/
def meshOf (c : TriErrorLit) : HyperTri.Mesh :=
  let nb := triNeighbours c
  let fix := c.fixed.getD #[]
  let ins := c.insulated.getD #[]
  let node (j : ℕ) : ℚ × ℚ :=
    (((c.nodes.getD j #[]).getD 0 ⟨0, 1⟩).toRat, ((c.nodes.getD j #[]).getD 1 ⟨0, 1⟩).toRat)
  let num (A : Option (Array RatLit)) (d : RatLit) : ℕ → ℚ := match A with
    | some A => fun k => (A.getD k ⟨0, 1⟩).toRat
    | none => fun _ => d.toRat
  let pol (A : Array Poly2Lit) (k : ℕ) : List (List ℚ) := poly2Of (A.getD k #[])
  { n := c.triangles.size, p := fun k i => node (triNode c k i),
    a := num c.aCells c.a, c := num c.cCells (c.c.getD ⟨0, 1⟩),
    f := match c.fCells with
      | some F => pol F
      | none => fun _ => poly2Of c.f,
    uh := pol c.uh, sx := pol c.sx, sy := pol c.sy, g := poly2Of (c.g.getD #[]),
    nbr := fun k i => nb.getD (k, i) (0, 0),
    kind := fun k i =>
      if nb.contains (k, i) then 0
      else if ins.contains #[k, i] then 1
      else if fix.contains #[k, i] then 2
      else 3 }

/-- A checked certificate. -/
structure VerifiedTriError where
  /-- The mesh. -/
  M : HyperTri.Mesh
  /-- The bound on the energy norm of the error. -/
  tol : ℚ
  /-- **Proof**: the checks of `HyperTri.Mesh.ok`. -/
  ok : M.ok = true
  /-- **Proof**: `η² ≤ tol²`. -/
  bound : M.eta2 ≤ tol ^ 2

/-- **The energy of the error is at most `tol²`**: for every solution `u` of the model
(`HyperTri.Sol`: continuous on each triangle, with a slope of finite energy, `u = g` on the fixed
sides, and the model holding in the weak sense),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the triangles. -/
theorem VerifiedTriError.energy_le (V : VerifiedTriError) (S : HyperTri.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok).trans (by exact_mod_cast V.bound)

/-- Check the fractions of a polynomial in `x` and `y`. -/
def checkPoly2 (nm : String) (p : Poly2Lit) : Except String Unit := do
  for r in p, n in [0:p.size] do checkVector s!"{nm}[{n}]" r r.size

/-- Validate a raw `tri-error` certificate. -/
def verifyTriError (c : TriErrorLit) : Except String VerifiedTriError := do
  unless c.kind = "tri-error" do throw s!"kind: expected \"tri-error\", got \"{c.kind}\""
  checkVector "a" #[c.a] 1
  checkVector "tol" #[c.tol] 1
  if let some x := c.c then checkVector "c" #[x] 1
  checkPoly2 "f" c.f
  checkPoly2 "g" (c.g.getD #[])
  for p in c.nodes, j in [0:c.nodes.size] do checkVector s!"nodes[{j}]" p 2
  let n := c.triangles.size
  if n = 0 then throw "triangles: need at least one triangle"
  for t in c.triangles, k in [0:n] do
    unless t.size = 3 do throw s!"triangles[{k}]: need 3 corners, got {t.size}"
    for j in t do
      unless j < c.nodes.size do throw s!"triangles[{k}]: no node {j}"
  for (nm, A) in [("uh", c.uh), ("sx", c.sx), ("sy", c.sy)] do
    unless A.size = n do throw s!"{nm}: need {n} polynomials (one per triangle), got {A.size}"
    for p in A, k in [0:n] do checkPoly2 s!"{nm}[{k}]" p
  for (nm, A) in [("aCells", c.aCells), ("cCells", c.cCells)] do
    if let some A := A then checkVector nm A n
  if let some F := c.fCells then
    unless F.size = n do throw s!"fCells: need {n} polynomials, got {F.size}"
    for p in F, k in [0:n] do checkPoly2 s!"fCells[{k}]" p
  for (nm, A) in [("fixed", c.fixed.getD #[]), ("insulated", c.insulated.getD #[])] do
    for s in A do
      unless s.size = 2 && s[0]! < n && s[1]! < 3 do
        throw s!"{nm}: {s} is not a side [triangle, side] with side 0, 1 or 2"
  let M := meshOf c
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  for k in [0:n] do
    unless decide (0 < HyperTri.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2)) do
      throw s!"triangle {k}: its corners must go counterclockwise (and not lie on a line)"
    unless decide (0 < M.a k) do throw s!"a: must be above 0 (triangle {k})"
    unless decide (0 ≤ M.c k) do throw s!"c: must be at least 0 (triangle {k})"
    unless Poly2.isZero (M.bal k) do
      throw s!"triangle {k}: the flux does not balance the load (∂sx/∂x + ∂sy/∂y ≠ c uh − f)"
    for i in [0:3] do
      unless M.sideOk k i do
        throw <| match M.kind k i with
          | 0 => s!"triangle {k}, side {i}: uh differs on the two sides of this shared side, or \
              the flow of the flux across it differs"
          | 1 => s!"triangle {k}, side {i}: the flux flows across this insulated side"
          | 2 => s!"triangle {k}, side {i}: uh differs from g on this fixed side"
          | _ => s!"triangle {k}, side {i}: no other triangle shares this side, and it is \
              listed neither in fixed nor in insulated"
  unless M.ok do throw "the check failed"
  let e2 := M.eta2
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : M.ok = true ∧ M.eta2 ≤ tol ^ 2 then
    return ⟨M, tol, h.1, h.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyTriError` it. -/
def verifyTriErrorJson (s : String) : Except String VerifiedTriError := do
  let j ← Json.parse s
  let c ← fromJson? (α := TriErrorLit) j
  verifyTriError c

end Englib.Cert

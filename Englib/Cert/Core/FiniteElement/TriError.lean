/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriCover
public import Englib.Core.FiniteElement.TriGoal
public import Englib.Cert.Core.FiniteElement.PlateError
public import Std.Data.HashMap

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
(`Englib.Core.FiniteElement.Tri`). The slope of `u` may blow up near corners, as it does at the
inner corner of an L-shaped region.

It also checks that no two triangles overlap (a straight line separates each pair) and that no
corner of a triangle lies inside a side on the edge (`Englib.Core.FiniteElement.TriCover`). So the
sums over the triangles are integrals over the region they make up.

## Main definitions

* `Cert.TriErrorLit`, `Cert.VerifiedTriError`, `Cert.verifyTriErrorJson`.

## Main statements

* `Cert.VerifiedTriError.energy_le`: **the energy of the error is at most `tol²`**.
* `Cert.VerifiedTriError.integral_union`: the triangles do not overlap.
* `Cert.VerifiedTriGoal.within`: **a quantity of interest lies in `[lo, hi]`** (optional `goal`).

## Tags

certificate, JSON, finite elements, triangles, error bound, a posteriori, Prager–Synge, Poisson
-/

@[expose] public section

open Englib.Run MeasureTheory

namespace Englib.Cert

/-- A polynomial in `x` and `y` as JSON rows. -/
abbrev Poly2Lit := Array (Array RatLit)

/-- A quantity of interest and its claimed range (untrusted). The quantity is
`Q(u) = Σ ∫ (weight · u + weightX · ∂u/∂x + weightY · ∂u/∂y)` over the triangles. -/
structure TriGoalLit where
  /-- The weight on `u`, one polynomial per triangle (0 if left out). -/
  weight : Option (Array Poly2Lit) := none
  /-- The weight on `∂u/∂x`, per triangle (0 if left out). -/
  weightX : Option (Array Poly2Lit) := none
  /-- The weight on `∂u/∂y`, per triangle (0 if left out). -/
  weightY : Option (Array Poly2Lit) := none
  /-- The finite element solution `z_h` of the dual problem, per triangle. -/
  zh : Array Poly2Lit
  /-- The balanced flux of the dual problem, part along `x`, per triangle. -/
  sx : Array Poly2Lit
  /-- The balanced flux of the dual problem, part along `y`, per triangle. -/
  sy : Array Poly2Lit
  /-- The claimed bound on the energy of the error of the dual problem. -/
  tol : RatLit
  /-- Claimed lower end of the quantity. -/
  lo : RatLit
  /-- Claimed upper end of the quantity. -/
  hi : RatLit
  deriving FromJson, ToJson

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
  /-- A quantity of interest and its claimed range (optional). -/
  goal : Option TriGoalLit := none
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

/-- The data of a certificate, converted to fractions once. -/
structure TriData where
  /-- Number of triangles. -/
  n : ℕ
  /-- The corners of each triangle. -/
  cor : Array (Array (ℚ × ℚ))
  /-- `a` per triangle. -/
  a : Array ℚ
  /-- `c` per triangle. -/
  c : Array ℚ
  /-- The load per triangle. -/
  f : Array (List (List ℚ))
  /-- The solution per triangle. -/
  uh : Array (List (List ℚ))
  /-- The flux, first part, per triangle. -/
  sx : Array (List (List ℚ))
  /-- The flux, second part, per triangle. -/
  sy : Array (List (List ℚ))
  /-- The value on the fixed sides. -/
  g : List (List ℚ)
  /-- The other side of each shared side. -/
  nbr : Std.HashMap (ℕ × ℕ) (ℕ × ℕ)
  /-- The kind of each side. -/
  kinds : Array (Array ℕ)

/-- Convert a certificate to fractions. -/
def triData (c : TriErrorLit) : TriData :=
  let nb := triNeighbours c
  let fix := c.fixed.getD #[]
  let ins := c.insulated.getD #[]
  let n := c.triangles.size
  let pts : Array (ℚ × ℚ) := c.nodes.map fun q => ((q.getD 0 ⟨0, 1⟩).toRat, (q.getD 1 ⟨0, 1⟩).toRat)
  let num (A : Option (Array RatLit)) (d : RatLit) : Array ℚ := match A with
    | some A => A.map RatLit.toRat
    | none => Array.replicate n d.toRat
  { n := n, cor := c.triangles.map fun t => t.map fun j => pts.getD j (0, 0),
    a := num c.aCells c.a, c := num c.cCells (c.c.getD ⟨0, 1⟩),
    f := match c.fCells with
      | some F => F.map poly2Of
      | none => Array.replicate n (poly2Of c.f),
    uh := c.uh.map poly2Of, sx := c.sx.map poly2Of, sy := c.sy.map poly2Of,
    g := poly2Of (c.g.getD #[]), nbr := nb,
    kinds := (Array.range n).map fun k => (Array.range 3).map fun i =>
      if nb.contains (k, i) then 0
      else if ins.contains #[k, i] then 1
      else if fix.contains #[k, i] then 2
      else 3 }

/-- The mesh of converted data: every value is looked up. -/
def meshOfData (d : TriData) : HyperTri.Mesh :=
  { n := d.n, p := fun k i => (d.cor.getD k #[]).getD i (0, 0),
    a := fun k => d.a.getD k 0, c := fun k => d.c.getD k 0, f := fun k => d.f.getD k [],
    uh := fun k => d.uh.getD k [], sx := fun k => d.sx.getD k [], sy := fun k => d.sy.getD k [],
    g := d.g, nbr := fun k i => d.nbr.getD (k, i) (0, 0),
    kind := fun k i => (d.kinds.getD k #[]).getD i 3, fx := fun _ => [], fy := fun _ => [] }

/-- The mesh described by a certificate. -/
def meshOf (c : TriErrorLit) : HyperTri.Mesh := meshOfData (triData c)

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
  /-- **Proof**: no two triangles overlap. -/
  sep : M.sepOk = true
  /-- **Proof**: no corner lies inside a side on the edge. -/
  hang : M.hangOk = true

/-- **The energy of the error is at most `tol²`**: for every solution `u` of the model
(`HyperTri.Sol`: continuous on each triangle, with a slope of finite energy, `u = g` on the fixed
sides, and the model holding in the weak sense),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the triangles. -/
theorem VerifiedTriError.energy_le (V : VerifiedTriError) (S : HyperTri.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok).trans (by exact_mod_cast V.bound)

/-- **The triangles do not overlap**: two of them meet on a set of zero area, so a sum of
integrals over the triangles is the integral over the region they make up. -/
theorem VerifiedTriError.integral_union (V : VerifiedTriError) {f : ℝ × ℝ → ℝ}
    (hf : ∀ k < V.M.n, IntegrableOn f (V.M.T k)) :
    ∫ z in V.M.region, f z = ∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k, f z :=
  V.M.integral_union V.sep hf

/-- Check the fractions of a polynomial in `x` and `y`. -/
def checkPoly2 (nm : String) (p : Poly2Lit) : Except String Unit := do
  for r in p, n in [0:p.size] do checkVector s!"{nm}[{n}]" r r.size

/-- Check each triangle and side of a mesh and say which one fails (for messages). -/
def triCellErrors (what : String) (M : HyperTri.Mesh) : Except String Unit := do
  let n := M.n
  for k in [0:n] do
    unless decide (0 < HyperTri.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2)) do
      throw s!"{what}triangle {k}: its corners must go counterclockwise (and not lie on a line)"
    unless decide (0 < M.a k) do throw s!"{what}a: must be above 0 (triangle {k})"
    unless decide (0 ≤ M.c k) do throw s!"{what}c: must be at least 0 (triangle {k})"
    unless Poly2.isZero (M.bal k) do
      throw s!"{what}triangle {k}: the flux does not balance the load (∂sx/∂x + ∂sy/∂y ≠ c uh − f)"
    for i in [0:3] do
      unless M.sideOk k i do
        throw <| match M.kind k i with
          | 0 => s!"{what}triangle {k}, side {i}: uh differs on the two sides of this shared \
              side, or the flow of the flux across it differs"
          | 1 => s!"{what}triangle {k}, side {i}: the flux flows across this insulated side"
          | 2 => s!"{what}triangle {k}, side {i}: uh differs from g on this fixed side"
          | _ => s!"{what}triangle {k}, side {i}: no other triangle shares this side, and it is \
              listed neither in fixed nor in insulated"

/-- The first pair of triangles in a common cell that no line separates, among the sorted
entries of `HyperTri.Mesh.gridEntries` (for the error message). -/
def overlapPair (M : HyperTri.Mesh) : List ((ℤ × ℤ) × ℕ) → Option (ℕ × ℕ)
  | [] => none
  | e :: rest =>
    match (rest.takeWhile fun f => f.1 == e.1).find? (fun f => !M.sepSym e.2 f.2) with
    | some f => some (e.2, f.2)
    | none => overlapPair M rest

/-- A side on the edge with a corner strictly inside it (for the error message): the
triangle, the side, and the corner. Only the corners within the `x` span of each side are
tried, as in `HyperTri.Mesh.hangFast`. -/
def hangingCorner (M : HyperTri.Mesh) : Option (ℕ × ℕ × (ℚ × ℚ)) := Id.run do
  let pts := M.corners.mergeSort fun Z W => decide (Z.1 ≤ W.1)
  let arr := pts.toArray
  for k in [0:M.n] do
    for i in [0:3] do
      if M.kind k i != 0 then
        let P := M.p k i
        let Q := M.p k (HyperTri.nx i)
        let lo := min P.1 Q.1
        let hi := max P.1 Q.1
        -- The first corner at or right of `lo`, by bisection.
        let mut a := 0
        let mut b := arr.size
        while a < b do
          let m := (a + b) / 2
          if arr[m]!.1 < lo then a := m + 1 else b := m
        let mut j := a
        while j < arr.size && arr[j]!.1 ≤ hi do
          if HyperTri.Mesh.inSide P Q arr[j]! then return some (k, i, arr[j]!)
          j := j + 1
  return none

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
  let D := triData c
  let M := meshOfData D
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  -- The checks on every triangle, on several cores; the messages only when one fails.
  unless M.okPar do
    triCellErrors "" M
    throw "the check failed"
  unless M.sepFast do
    if let some (a, b) := overlapPair M (M.gridEntries M.gridStep) then
      throw s!"triangles {min a b} and {max a b} overlap (no line separates them)"
    throw "the check failed"
  unless M.hangFast do
    if let some (k, i, Z) := hangingCorner M then
      throw s!"triangle {k}, side {i}: the corner at ({Z.1}, {Z.2}) lies inside this side on \
        the edge (a hanging corner; split the side there)"
    throw "the check failed"
  let e2 := M.eta2Par
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : M.okPar = true ∧ M.eta2Par ≤ tol ^ 2 ∧ M.sepFast = true ∧ M.hangFast = true then
    return ⟨M, tol, M.okPar_eq ▸ h.1, M.eta2_le_eta2Up.trans (M.eta2Par_eq ▸ h.2.1),
      M.sepOk_of_sepFast h.2.2.1,
      M.hangOk_of_hangFast h.2.2.2⟩
  else
    throw "the check failed"

/-- A checked quantity of interest. -/
structure VerifiedTriGoal where
  /-- The checked certificate. -/
  V : VerifiedTriError
  /-- The weight on `u`, per triangle. -/
  w0 : ℕ → List (List ℚ)
  /-- The weight on `∂u/∂x`. -/
  wx : ℕ → List (List ℚ)
  /-- The weight on `∂u/∂y`. -/
  wy : ℕ → List (List ℚ)
  /-- The dual solution. -/
  zh : ℕ → List (List ℚ)
  /-- The dual flux, part along `x`. -/
  dsx : ℕ → List (List ℚ)
  /-- The dual flux, part along `y`. -/
  dsy : ℕ → List (List ℚ)
  /-- The bound for the dual problem. -/
  tolD : ℚ
  /-- Lower end. -/
  lo : ℚ
  /-- Upper end. -/
  hi : ℚ
  /-- **Proof**: the bound of the first problem is above 0. -/
  tol_pos : 0 < V.tol
  /-- **Proof**: the bound of the dual problem is above 0. -/
  tolD_pos : 0 < tolD
  /-- **Proof**: the checks of the dual problem. -/
  okD : (V.M.withDual w0 wx wy zh dsx dsy).ok = true
  /-- **Proof**: the energy bound of the dual problem. -/
  boundD : (V.M.withDual w0 wx wy zh dsx dsy).eta2 ≤ tolD ^ 2
  /-- **Proof**: the range holds the estimate with room `tol · tolD` on both sides. -/
  range : lo ≤ V.M.goalEst (V.M.withDual w0 wx wy zh dsx dsy) - V.tol * tolD ∧
    V.M.goalEst (V.M.withDual w0 wx wy zh dsx dsy) + V.tol * tolD ≤ hi

/-- **The quantity of interest lies in `[lo, hi]`**: for every solution `u` of the model and
every solution `z` of the dual problem (both of the kind `HyperTri.Sol`),
`lo ≤ Σ ∫ (weight · u + weightX · ∂u/∂x + weightY · ∂u/∂y) ≤ hi`. -/
theorem VerifiedTriGoal.within (G : VerifiedTriGoal) (S : HyperTri.Sol G.V.M)
    (Z : HyperTri.Sol (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy)) :
    (G.lo : ℝ) ≤ S.goal (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) ∧
      S.goal (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) ≤ G.hi := by
  have h := S.goal_near G.V.ok G.okD Z G.tol_pos G.tolD_pos G.V.bound G.boundD
  have r1 : (G.lo : ℝ) ≤ (G.V.M.goalEst (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) : ℝ) -
      (G.V.tol : ℝ) * G.tolD := by exact_mod_cast G.range.1
  have r2 : (G.V.M.goalEst (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) : ℝ) +
      (G.V.tol : ℝ) * G.tolD ≤ G.hi := by exact_mod_cast G.range.2
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Polynomials per triangle from JSON (`[]`, that is 0, for each triangle if left out). -/
def triPolys (n : ℕ) (A : Option (Array Poly2Lit)) : Array (List (List ℚ)) :=
  match A with
  | some A => A.map poly2Of
  | none => Array.replicate n []

/-- Validate the `goal` of a raw `tri-error` certificate; `none` when it has none. -/
def verifyTriGoal (c : TriErrorLit) : Except String (Option VerifiedTriGoal) := do
  let some g := c.goal | return none
  let V ← verifyTriError c
  let n := V.M.n
  for (nm, A) in [("weight", g.weight), ("weightX", g.weightX), ("weightY", g.weightY),
      ("zh", some g.zh), ("sx", some g.sx), ("sy", some g.sy)] do
    if let some A := A then
      unless A.size = n do
        throw s!"goal.{nm}: need {n} polynomials (one per triangle), got {A.size}"
      for p in A, k in [0:n] do checkPoly2 s!"goal.{nm}[{k}]" p
  checkVector "goal.tol" #[g.tol, g.lo, g.hi] 3
  let W0 := triPolys n g.weight
  let WX := triPolys n g.weightX
  let WY := triPolys n g.weightY
  let ZH := triPolys n (some g.zh)
  let SX := triPolys n (some g.sx)
  let SY := triPolys n (some g.sy)
  let w0 := fun k => W0.getD k []
  let wx := fun k => WX.getD k []
  let wy := fun k => WY.getD k []
  let zh := fun k => ZH.getD k []
  let dsx := fun k => SX.getD k []
  let dsy := fun k => SY.getD k []
  let D := V.M.withDual w0 wx wy zh dsx dsy
  unless D.okPar do
    triCellErrors "goal: dual problem, " D
    throw "goal: the dual problem fails its checks"
  let tolD := g.tol.toRat
  unless decide (0 < tolD) do throw "goal.tol: must be above 0"
  unless decide (0 < V.tol) do throw "tol: must be above 0"
  let e2 := D.eta2Par
  unless decide (e2 ≤ tolD ^ 2) do
    throw s!"goal: the error of the dual problem may exceed goal.tol: the smallest that can be \
      proved is about {showDecUp (plateSqrtUp e2) 9}"
  let est := V.M.goalEst D
  let lo := g.lo.toRat
  let hi := g.hi.toRat
  let w := V.tol * tolD
  unless decide (lo ≤ est - w ∧ est + w ≤ hi) do
    throw s!"goal: the range may be too narrow: the estimate is {showDec est 9} and the proved \
      half-width is {showDecUp w 9}, so the smallest range is [{showDec (est - w) 9}, \
      {showDecUp (est + w) 9}]"
  if h : 0 < V.tol ∧ 0 < tolD ∧ D.okPar = true ∧ D.eta2Par ≤ tolD ^ 2 ∧
      (lo ≤ est - w ∧ est + w ≤ hi) then
    return some ⟨V, w0, wx, wy, zh, dsx, dsy, tolD, lo, hi, h.1, h.2.1, D.okPar_eq ▸ h.2.2.1,
      D.eta2_le_eta2Up.trans (D.eta2Par_eq ▸ h.2.2.2.1), h.2.2.2.2⟩
  else
    throw "goal: the check failed"

/-- Parse a JSON string and `verifyTriError` it. -/
def verifyTriErrorJson (s : String) : Except String VerifiedTriError := do
  let j ← Json.parse s
  let c ← fromJson? (α := TriErrorLit) j
  verifyTriError c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreTriError

open Englib.Run Englib.Cert

/-- Checks `tri-error` certificates. -/
def checkTriError : KindCheck := .simple fun contents => do
  let lit ← (Json.parse contents >>= fromJson? (α := TriErrorLit))
  let V ← verifyTriError lit
  let G ← verifyTriGoal lit
  let goal := match G with
    | some G => s!"; for every solution, the quantity Σ ∫ (weight · u + weightX · ∂u/∂x + \
        weightY · ∂u/∂y) lies in [{showDec G.lo 9}, {showDecUp G.hi 9}]"
    | none => ""
  pure ("error-bounded",
    s!"  (the energy of the error of every solution, \
      Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²), is at most {showDecUp V.tol 9}², \
      on {V.M.n} triangles{goal}); ",
    ["the equation -div (a ∇u) + c u = f, its constants, its load and its side conditions \
        are the right model",
      "the region made of the triangles has the right shape (the checker proves that they \
        do not overlap, but not that they match the drawing of the part)",
      "the true solution has a slope of finite energy and solves the model in the weak sense; \
        its slope may grow without limit near corners",
      "the bound is on the energy of the error, not on the error at each point; a \
        quantity of interest (goal) is an integral, never the value at one point",
      "with a goal: the dual problem has a solution of the same kind"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tri-error", check := checkTriError }]

end Englib.Cert.Kinds.CoreTriError

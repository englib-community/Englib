/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTri.Defs
public import Englib.Core.FiniteElement.ElasTriLower.Defs
public import Englib.Cert.Core.FiniteElement.TriError
public import Std.Data.HashSet.Basic

/-!
# Certificates: the error of a plane elasticity solution on a mesh of triangles

```json
{ "kind": "elastic-tri-error",
  "nodes": [[0, 0], ...],
  "triangles": [[0, 1, 2], ...],
  "C": [[c11, c12, c13], [c12, c22, c23], [c13, c23, c33]],
  "ux": [ <polynomial>, ... ], "uy": [ ... ],
  "sxx": [ ... ], "syy": [ ... ], "sxy": [ ... ],
  "edges": [{"side": [0, 0], "fix": "xy"}, {"side": [3, 2], "pressure": <polynomial>}, ...],
  "tol": 0.003 }
```

The model is plane elasticity (plane stress or plane strain) with small displacements: a body
made of triangles, a linear material on each (`C`, stress `= C` strain in Voigt's notation
`(ε_xx, ε_yy, γ_xy)`, `(σ_xx, σ_yy, σ_xy)`), a load per unit of area `b = [bx, by]` (0 if left
out) and, on the sides on the edge, fixed displacements or loads. `C` is the same everywhere or
given per triangle in `CCells`; `b` likewise in `bCells`.

`nodes`, `triangles` and the sides are as in `tri-error`: corners counterclockwise, side `i`
from corner `i` to the next. Every side on the edge of the region must be listed once in `edges`
as `{"side": [triangle, side], …}`, with `fix` (`"x"`, `"y"` or `"xy"`: those parts of the
displacement equal `g = [gx, gy]`, 0 if left out) and, for the parts not fixed, a `pressure`
(force per unit of length pushing into the region) and a `shear` (force per unit of length along
the side, from its corner `i` to the next), polynomials, 0 if left out. A free side has neither.

`ux[k]`, `uy[k]` are the finite element displacement on triangle `k`, and `sxx[k]`, `syy[k]`,
`sxy[k]` a balanced stress built by the producer.

The checker tests with exact fractions that `C` is invertible with a positive definite inverse,
that the stress balances the load in every triangle, that the displacement and the traction of
the stress are the same seen from both triangles of every shared side, and that on the edge each
part of the displacement is fixed or its traction is the load. Then it proves that for **every**
true displacement `u` (in the usual weak sense), the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `tol²` (`Englib.Core.FiniteElement.ElasTri`).

It also checks that no two triangles overlap and that no corner lies inside a side on the edge
(`Englib.Core.FiniteElement.TriCover`).

## Main definitions

* `Cert.ElasticTriLit`, `Cert.VerifiedElasticTri`, `Cert.verifyElasticTri`.

## Tags

certificate, JSON, finite elements, triangles, elasticity, error bound, a posteriori,
constitutive relation error, Prager–Synge
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A side on the edge of the region and what holds there (untrusted). -/
structure ElasticEdgeLit where
  /-- The side, `[triangle, side]`. -/
  side : Array Nat
  /-- The fixed parts of the displacement: `"x"`, `"y"`, `"xy"`, or none. -/
  fix : Option String := none
  /-- The pressure on the side (0 if left out). -/
  pressure : Option Poly2Lit := none
  /-- The shear on the side (0 if left out). -/
  shear : Option Poly2Lit := none
  deriving FromJson, ToJson

/-- A test displacement for a lower bound on the error, and the claimed bound (untrusted). -/
structure ElasticLowerLit where
  /-- The test displacement, part along `x`, one polynomial per triangle. -/
  wx : Array Poly2Lit
  /-- The test displacement, part along `y`, one polynomial per triangle. -/
  wy : Array Poly2Lit
  /-- The claimed lower bound on the energy norm of the error. -/
  lo : RatLit
  deriving FromJson, ToJson, Repr

/-- A recovered stress, such as the smoothed stress of a Zienkiewicz–Zhu estimate, and the
claimed range of the effectivity index of its estimate (untrusted). -/
structure ElasticRecLit where
  /-- The recovered stress `σ_xx`, one polynomial per triangle. -/
  sxx : Array Poly2Lit
  /-- The recovered stress `σ_yy`. -/
  syy : Array Poly2Lit
  /-- The recovered stress `σ_xy`. -/
  sxy : Array Poly2Lit
  /-- The claimed range `[lo, hi]` of the effectivity index `η* / √E`. -/
  effectivity : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ElasticTriLit where
  /-- Must be `"elastic-tri-error"`. -/
  kind : String
  /-- The corner points, `[x, y]`. -/
  nodes : Array (Array RatLit)
  /-- The triangles: three indices into `nodes`, counterclockwise. -/
  triangles : Array (Array Nat)
  /-- The stiffness, three rows of three (Voigt's notation), the same on every triangle. -/
  C : Option (Array (Array RatLit)) := none
  /-- The stiffness per triangle (replaces `C`). -/
  CCells : Option (Array (Array (Array RatLit))) := none
  /-- The load per unit of area, `[bx, by]` (0 if left out). -/
  b : Option (Array Poly2Lit) := none
  /-- The load per triangle, `[[bx, by], ...]` (replaces `b`). -/
  bCells : Option (Array (Array Poly2Lit)) := none
  /-- The displacement, part along `x`, one polynomial per triangle. -/
  ux : Array Poly2Lit
  /-- The displacement, part along `y`. -/
  uy : Array Poly2Lit
  /-- The balanced stress `σ_xx`, per triangle. -/
  sxx : Array Poly2Lit
  /-- The balanced stress `σ_yy`, per triangle. -/
  syy : Array Poly2Lit
  /-- The balanced stress `σ_xy`, per triangle. -/
  sxy : Array Poly2Lit
  /-- The displacement where fixed, `[gx, gy]` (0 if left out). -/
  g : Option (Array Poly2Lit) := none
  /-- The sides on the edge. -/
  edges : Array ElasticEdgeLit
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  /-- A lower bound on the error (optional). -/
  lower : Option ElasticLowerLit := none
  /-- A recovered stress and the effectivity of its estimate (optional; needs `lower`). -/
  recovered : Option ElasticRecLit := none
  deriving FromJson, ToJson

/-- Node index of corner `i` of triangle `k` (0 if missing). -/
def elasNode (c : ElasticTriLit) (k i : Nat) : Nat := (c.triangles.getD k #[]).getD i 0

/-- For each side `(k, i)`, the side of another triangle with the same corners in opposite
order, if there is one. -/
def elasNeighbours (c : ElasticTriLit) : Std.HashMap (Nat × Nat) (Nat × Nat) := Id.run do
  let mut bySide : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for k in [0:c.triangles.size] do
    for i in [0:3] do
      bySide := bySide.insert (elasNode c k i, elasNode c k (HyperTri.nx i)) (k, i)
  let mut nb : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for k in [0:c.triangles.size] do
    for i in [0:3] do
      if let some s := bySide.get? (elasNode c k (HyperTri.nx i), elasNode c k i) then
        nb := nb.insert (k, i) s
  return nb

/-- A matrix of three rows of three fractions (0 where missing). -/
def mat3Of (A : Array (Array RatLit)) : Nat → Nat → Rat :=
  fun i j => ((A.getD i #[]).getD j ⟨0, 1⟩).toRat

/-- The data of a certificate, converted to fractions once. -/
structure ElasData where
  /-- Number of triangles. -/
  n : Nat
  /-- The corners of each triangle. -/
  cor : Array (Array (Rat × Rat))
  /-- The stiffness per triangle. -/
  C : Array (Nat → Nat → Rat)
  /-- The load per triangle, `(bx, by)`. -/
  b : Array (List (List Rat) × List (List Rat))
  /-- The displacement and the stress, per triangle. -/
  ux : Array (List (List Rat))
  /-- The displacement, part along `y`. -/
  uy : Array (List (List Rat))
  /-- `σ_xx`. -/
  sxx : Array (List (List Rat))
  /-- `σ_yy`. -/
  syy : Array (List (List Rat))
  /-- `σ_xy`. -/
  sxy : Array (List (List Rat))
  /-- The displacement where fixed. -/
  gx : List (List Rat)
  /-- The displacement where fixed, part along `y`. -/
  gy : List (List Rat)
  /-- The other side of each shared side. -/
  nbr : Std.HashMap (Nat × Nat) (Nat × Nat)
  /-- The sides on the edge: fixed parts, pressure, shear. -/
  edge : Std.HashMap (Nat × Nat) (Bool × Bool × List (List Rat) × List (List Rat))

/-- Convert a certificate to fractions. -/
def elasData (c : ElasticTriLit) : ElasData :=
  let n := c.triangles.size
  let pts : Array (Rat × Rat) :=
    c.nodes.map fun q => ((q.getD 0 ⟨0, 1⟩).toRat, (q.getD 1 ⟨0, 1⟩).toRat)
  let C0 := mat3Of (c.C.getD #[])
  let b0 := c.b.getD #[]
  let pb (B : Array Poly2Lit) : List (List Rat) × List (List Rat) :=
    (poly2Of (B.getD 0 #[]), poly2Of (B.getD 1 #[]))
  let g := c.g.getD #[]
  { n := n, cor := c.triangles.map fun t => t.map fun j => pts.getD j (0, 0),
    C := match c.CCells with
      | some A => A.map mat3Of
      | none => Array.replicate n C0,
    b := match c.bCells with
      | some A => A.map pb
      | none => Array.replicate n (pb b0),
    ux := c.ux.map poly2Of, uy := c.uy.map poly2Of, sxx := c.sxx.map poly2Of,
    syy := c.syy.map poly2Of, sxy := c.sxy.map poly2Of,
    gx := poly2Of (g.getD 0 #[]), gy := poly2Of (g.getD 1 #[]), nbr := elasNeighbours c,
    edge := c.edges.foldl (init := {}) fun m e =>
      let f := e.fix.getD ""
      m.insert (e.side.getD 0 0, e.side.getD 1 0)
        (f == "x" || f == "xy", f == "y" || f == "xy", poly2Of (e.pressure.getD #[]),
          poly2Of (e.shear.getD #[])) }

/-- The mesh of converted data: every value is looked up. A side that is neither shared nor
listed in `edges` gets kind 2, which the checks refuse. -/
def elasMeshOfData (d : ElasData) : ElasTri.Mesh :=
  let ed (k i : Nat) := d.edge.getD (k, i) (false, false, [], [])
  { n := d.n, p := fun k i => (d.cor.getD k #[]).getD i (0, 0),
    C := fun k => d.C.getD k (fun _ _ => 0),
    bx := fun k => (d.b.getD k ([], [])).1, by_ := fun k => (d.b.getD k ([], [])).2,
    ux := fun k => d.ux.getD k [], uy := fun k => d.uy.getD k [],
    sxx := fun k => d.sxx.getD k [], syy := fun k => d.syy.getD k [],
    sxy := fun k => d.sxy.getD k [], gx := d.gx, gy := d.gy,
    nbr := fun k i => d.nbr.getD (k, i) (0, 0),
    kind := fun k i => if d.nbr.contains (k, i) then 0 else if d.edge.contains (k, i) then 1
      else 2,
    fixX := fun k i => (ed k i).1, fixY := fun k i => (ed k i).2.1,
    pr := fun k i => (ed k i).2.2.1, sh := fun k i => (ed k i).2.2.2 }

/-- A checked certificate. -/
structure VerifiedElasticTri where
  /-- The mesh. -/
  M : ElasTri.Mesh
  /-- The bound on the energy norm of the error. -/
  tol : Rat
  /-- **Proof**: the checks of `ElasTri.Mesh.ok`, run on several cores. -/
  ok : M.okPar = true
  /-- **Proof**: `η² ≤ tol²`, with `η²` rounded up (`eta2Par`). -/
  bound : M.eta2Par ≤ tol ^ 2
  /-- **Proof**: no two triangles overlap (the fast check, `sepFastQ`). -/
  sep : M.shape.sepFastQ = true
  /-- **Proof**: no corner lies inside a side on the edge (the fast check). -/
  hang : M.shape.hangFast = true

/-- Check each triangle and side and say which one fails (for messages). -/
def elasCellErrors (M : ElasTri.Mesh) : Except String Unit := do
  for k in [0:M.n] do
    unless decide (0 < HyperTri.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2)) do
      throw s!"triangle {k}: its corners must go counterclockwise (and not lie on a line)"
    unless M.matOk k do
      throw s!"C (triangle {k}): the stiffness must be symmetric and positive definite (its \
        inverse is checked exactly, with three pivots above 0)"
    unless Poly2.isZero (M.balX k) do
      throw s!"triangle {k}: the stress does not balance the load along x \
        (∂sxx/∂x + ∂sxy/∂y + bx ≠ 0)"
    unless Poly2.isZero (M.balY k) do
      throw s!"triangle {k}: the stress does not balance the load along y \
        (∂sxy/∂x + ∂syy/∂y + by ≠ 0)"
    for i in [0:3] do
      unless M.sideOk k i do
        throw <| match M.kind k i with
          | 0 => s!"triangle {k}, side {i}: the displacement differs on the two sides of this \
              shared side, or the traction of the stress across it differs"
          | 1 => s!"triangle {k}, side {i}: on this side on the edge, a fixed part of the \
              displacement differs from g, or the traction of the stress differs from the load \
              (pressure and shear)"
          | _ => s!"triangle {k}, side {i}: no other triangle shares this side, and it is not \
              listed in edges"

/-- The stiffness is symmetric (checked for messages: the proof does not need it, the inverse
being symmetric). -/
def mat3Symm (C : Nat → Nat → Rat) : Bool := C 0 1 == C 1 0 && C 0 2 == C 2 0 && C 1 2 == C 2 1

/-- Check a matrix of three rows of three fractions. -/
def checkMat3 (nm : String) (A : Array (Array RatLit)) : Except String Unit := do
  unless A.size = 3 do throw s!"{nm}: need 3 rows, got {A.size}"
  for r in A, i in [0:3] do checkVector s!"{nm}[{i}]" r 3

/-- Validate a raw `elastic-tri-error` certificate. -/
def verifyElasticTri (c : ElasticTriLit) : Except String VerifiedElasticTri := do
  unless c.kind = "elastic-tri-error" do
    throw s!"kind: expected \"elastic-tri-error\", got \"{c.kind}\""
  checkVector "tol" #[c.tol] 1
  for p in c.nodes, j in [0:c.nodes.size] do checkVector s!"nodes[{j}]" p 2
  let n := c.triangles.size
  if n = 0 then throw "triangles: need at least one triangle"
  for t in c.triangles, k in [0:n] do
    unless t.size = 3 do throw s!"triangles[{k}]: need 3 corners, got {t.size}"
    for j in t do
      unless j < c.nodes.size do throw s!"triangles[{k}]: no node {j}"
  match c.C, c.CCells with
  | _, some A =>
    unless A.size = n do throw s!"CCells: need {n} matrices (one per triangle), got {A.size}"
    for m in A, k in [0:n] do checkMat3 s!"CCells[{k}]" m
  | some m, none => checkMat3 "C" m
  | none, none => throw "C: the stiffness is missing (give C or CCells)"
  if let some B := c.b then
    unless B.size = 2 do throw s!"b: need [bx, by], got {B.size} polynomials"
    for p in B, j in [0:2] do checkPoly2 s!"b[{j}]" p
  if let some A := c.bCells then
    unless A.size = n do throw s!"bCells: need {n} pairs (one per triangle), got {A.size}"
    for B in A, k in [0:n] do
      unless B.size = 2 do throw s!"bCells[{k}]: need [bx, by]"
      for p in B, j in [0:2] do checkPoly2 s!"bCells[{k}][{j}]" p
  if let some G := c.g then
    unless G.size = 2 do throw s!"g: need [gx, gy], got {G.size} polynomials"
    for p in G, j in [0:2] do checkPoly2 s!"g[{j}]" p
  for (nm, A) in [("ux", c.ux), ("uy", c.uy), ("sxx", c.sxx), ("syy", c.syy), ("sxy", c.sxy)] do
    checkTriPolys nm n A
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for e in c.edges, j in [0:c.edges.size] do
    unless e.side.size = 2 && e.side[0]! < n && e.side[1]! < 3 do
      throw s!"edges[{j}].side: {e.side} is not a side [triangle, side] with side 0, 1 or 2"
    let s := (e.side[0]!, e.side[1]!)
    if seen.contains s then throw s!"edges[{j}]: the side {e.side} is listed twice"
    seen := seen.insert s
    if let some f := e.fix then
      unless f == "x" || f == "y" || f == "xy" do
        throw s!"edges[{j}].fix: expected \"x\", \"y\" or \"xy\", got \"{f}\""
    if let some p := e.pressure then checkPoly2 s!"edges[{j}].pressure" p
    if let some p := e.shear then checkPoly2 s!"edges[{j}].shear" p
  let D := elasData c
  let M := elasMeshOfData D
  for k in [0:n] do
    unless mat3Symm (M.C k) do throw s!"C (triangle {k}): the stiffness must be symmetric"
  for e in c.edges, j in [0:c.edges.size] do
    if D.nbr.contains (e.side[0]!, e.side[1]!) then
      throw s!"edges[{j}]: the side {e.side} is shared by two triangles, not on the edge"
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  unless M.okPar do
    elasCellErrors M
    throw "the check failed"
  let Sh := M.shape
  unless Sh.sepFastQ do
    if let some (a, b) := overlapPair Sh (Sh.gridEntries Sh.gridStepQ) then
      throw s!"triangles {min a b} and {max a b} overlap (no line separates them)"
    throw "the check failed"
  unless Sh.hangFast do
    if let some (k, i, Z) := hangingCorner Sh then
      throw s!"triangle {k}, side {i}: the corner at ({Z.1}, {Z.2}) lies inside this side on \
        the edge (a hanging corner; split the side there)"
    throw "the check failed"
  let e2 := M.eta2Par
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : M.okPar = true ∧ M.eta2Par ≤ tol ^ 2 ∧ Sh.sepFastQ = true ∧ Sh.hangFast = true then
    return ⟨M, tol, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    throw "the check failed"

/-- A checked lower bound on the error of plane elasticity. -/
structure VerifiedElasticLower where
  /-- The checked certificate. -/
  V : VerifiedElasticTri
  /-- The test displacement, part along `x`. -/
  w1 : Nat → List (List Rat)
  /-- The test displacement, part along `y`. -/
  w2 : Nat → List (List Rat)
  /-- The lower bound on the energy norm of the error. -/
  lo : Rat
  /-- **Proof**: the bound is not negative. -/
  lo_nonneg : 0 ≤ lo
  /-- **Proof**: `w` is a test displacement. -/
  test : V.M.testOk w1 w2 = true
  /-- **Proof**: the residual, rounded down, is above 0. -/
  res_pos : 0 < V.M.lowerResPar w1 w2
  /-- **Proof**: `lo² N ≤ r²`, with `N` rounded up and `r` rounded down. -/
  bound : lo ^ 2 * V.M.lowerNormPar w1 w2 ≤ V.M.lowerResPar w1 w2 ^ 2

/-- A checked range for the effectivity index of the estimate of a recovered stress. -/
structure VerifiedElasticRec where
  /-- The checked lower bound (with the certificate). -/
  L : VerifiedElasticLower
  /-- The recovered stress `σ_xx`. -/
  rxx : Nat → List (List Rat)
  /-- The recovered stress `σ_yy`. -/
  ryy : Nat → List (List Rat)
  /-- The recovered stress `σ_xy`. -/
  rxy : Nat → List (List Rat)
  /-- Lower end of the effectivity index. -/
  tlo : Rat
  /-- Upper end of the effectivity index. -/
  thi : Rat
  /-- **Proof**: the lower end is not negative. -/
  tlo_nonneg : 0 ≤ tlo
  /-- **Proof**: `tlo² tol² ≤ η*²`, with `η*²` rounded down. -/
  low : tlo ^ 2 * L.V.tol ^ 2 ≤ L.V.M.recDownPar rxx ryy rxy
  /-- **Proof**: `η*² ≤ thi² lo²`, with `η*²` rounded up. -/
  high : (L.V.M.withStress rxx ryy rxy).eta2Par ≤ thi ^ 2 * L.lo ^ 2

/-- The first side where a test displacement fails its checks (for messages). -/
def elasTestSideError (M : ElasTri.Mesh) (w1 w2 : Nat → List (List Rat)) :
    Option (Nat × Nat) := Id.run do
  for k in [0:M.n] do
    for i in [0:3] do
      unless M.testSideOk w1 w2 k i do return some (k, i)
  return none

/-- Validate the `lower` of a raw `elastic-tri-error` certificate, given the checked
certificate; `none` when it has none. -/
def verifyElasticLower (c : ElasticTriLit) (V : VerifiedElasticTri) :
    Except String (Option VerifiedElasticLower) := do
  let some l := c.lower | return none
  checkTriPolys "lower.wx" V.M.n l.wx
  checkTriPolys "lower.wy" V.M.n l.wy
  checkVector "lower.lo" #[l.lo] 1
  let W1 := triPolys V.M.n (some l.wx)
  let W2 := triPolys V.M.n (some l.wy)
  let w1 := fun k => W1.getD k []
  let w2 := fun k => W2.getD k []
  let lo := l.lo.toRat
  unless decide (0 ≤ lo) do throw "lower.lo: must be at least 0"
  unless V.M.testOk w1 w2 do
    match elasTestSideError V.M w1 w2 with
    | some (k, i) =>
      throw s!"lower: triangle {k}, side {i}: w must be the same on both sides of a shared \
        side and 0 in each fixed direction"
    | none => throw "lower: w is not a test displacement"
  let r := V.M.lowerResPar w1 w2
  let N := V.M.lowerNormPar w1 w2
  unless decide (0 < r) do
    throw "lower: w proves nothing (Σ ∫ (b · w − C ε(uh) · ε(w)) + the work of the loads on \
      the edge is not above 0); use an approximation of the error u − uh as w"
  unless decide (lo ^ 2 * N ≤ r ^ 2) do
    throw s!"lower: lo is too high: the largest that w proves is about \
      {showDec (triSqrtDown (r ^ 2 / N)) 9}"
  if h : 0 ≤ lo ∧ V.M.testOk w1 w2 = true ∧ 0 < r ∧ lo ^ 2 * N ≤ r ^ 2 then
    return some ⟨V, w1, w2, lo, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    throw "lower: the check failed"

/-- Validate the `recovered` of a raw `elastic-tri-error` certificate, given its checked lower
bound; `none` when it has none. -/
def verifyElasticRec (c : ElasticTriLit) (L? : Option VerifiedElasticLower) :
    Except String (Option VerifiedElasticRec) := do
  let some rc := c.recovered | return none
  let some L := L?
    | throw "recovered: needs lower (a lower bound on the error) to bound the effectivity"
  let n := L.V.M.n
  checkTriPolys "recovered.sxx" n rc.sxx
  checkTriPolys "recovered.syy" n rc.syy
  checkTriPolys "recovered.sxy" n rc.sxy
  checkVector "recovered.effectivity" rc.effectivity 2
  let AXX := triPolys n (some rc.sxx)
  let AYY := triPolys n (some rc.syy)
  let AXY := triPolys n (some rc.sxy)
  let rxx := fun k => AXX.getD k []
  let ryy := fun k => AYY.getD k []
  let rxy := fun k => AXY.getD k []
  let tlo := (rc.effectivity.getD 0 ⟨0, 1⟩).toRat
  let thi := (rc.effectivity.getD 1 ⟨0, 1⟩).toRat
  unless decide (0 ≤ tlo) do throw "recovered.effectivity: the lower end must be at least 0"
  let down := L.V.M.recDownPar rxx ryy rxy
  let up := (L.V.M.withStress rxx ryy rxy).eta2Par
  let tol := L.V.tol
  unless decide (tlo ^ 2 * tol ^ 2 ≤ down) do
    throw s!"recovered.effectivity: the lower end is too high: the estimate is about \
      {showDec (triSqrtDown down) 9} and the error may be as large as tol = {showDecUp tol 9}, \
      so the largest lower end that can be proved is about \
      {showDec (triSqrtDown (down / tol ^ 2)) 6}"
  unless decide (up ≤ thi ^ 2 * L.lo ^ 2) do
    throw s!"recovered.effectivity: the upper end is too low: the estimate is about \
      {showDecUp (plateSqrtUp up) 9} and the error may be as small as lower.lo = \
      {showDec L.lo 9}, so the smallest upper end that can be proved is about \
      {showDecUp (plateSqrtUp (up / L.lo ^ 2)) 6}"
  if h : 0 ≤ tlo ∧ tlo ^ 2 * tol ^ 2 ≤ down ∧ up ≤ thi ^ 2 * L.lo ^ 2 then
    return some ⟨L, rxx, ryy, rxy, tlo, thi, h.1, h.2.1, h.2.2⟩
  else
    throw "recovered: the check failed"

/-- `verifyElasticTri` of a certificate's JSON value. -/
def verifyElasticTriOfJson (j : Json) : Except String VerifiedElasticTri := do
  let c ← fromJson? (α := ElasticTriLit) j
  verifyElasticTri c

/-- Parse a JSON string and `verifyElasticTri` it. -/
def verifyElasticTriJson (s : String) : Except String VerifiedElasticTri := do
  let j ← Json.parse s
  verifyElasticTriOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreElasticTriError

open Englib.Run Englib.Cert

/-- Checks `elastic-tri-error` certificates. -/
def checkElasticTri : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := ElasticTriLit) j)
  let V ← verifyElasticTri lit
  let L ← verifyElasticLower lit V
  let R ← verifyElasticRec lit L
  let lower := match L with
    | some L => s!", and at least {showDec L.lo 9}²"
    | none => ""
  let rec_ := match R with
    | some R => s!"; the effectivity index of the recovered stress estimate lies in \
        [{showDec R.tlo 6}, {showDecUp R.thi 6}]"
    | none => ""
  pure ("error-bounded",
    s!"  (the energy of the error of every true displacement, \
      Σ ∫ ε(u − u_h) · C ε(u − u_h), is at most {showDecUp V.tol 9}²{lower}, \
      on {V.M.n} triangles{rec_}); ",
    ["plane elasticity with small displacements and a linear material (plane stress or plane \
        strain, C, its loads and its fixed sides) is the right model; for plane stress the \
        energy is per unit of thickness unless C includes it",
      "the region made of the triangles has the right shape (the checker proves that they \
        do not overlap, but not that they match the drawing of the part)",
      "the true displacement has strains of finite energy and solves the model in the weak \
        sense; its strains may grow without limit near corners",
      "the bound is on the energy of the error, not on the stress or the displacement at \
        each point; it says nothing about the strength of the part"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "elastic-tri-error", check := checkElasticTri }]

end Englib.Cert.Kinds.CoreElasticTriError

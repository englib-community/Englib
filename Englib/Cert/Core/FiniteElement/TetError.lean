/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetCover.Defs
public import Englib.Core.FiniteElement.TetGoal.Defs
public import Englib.Cert.Core.FiniteElement.PlateError
public import Std.Data.HashMap

/-!
# Certificates: the error of a finite element solution on a mesh of tetrahedra

```json
{ "kind": "tet-error",
  "nodes": [[0, 0, 0], ...],
  "tetrahedra": [[0, 1, 2, 3], ...],
  "a": 200, "f": 0,
  "u": [ <value at each node> ], "flow": [[ <flow out through each face> ], ...],
  "fixed": [{ "faces": [[0, 3], ...], "value": 20 }],
  "inflow": [{ "face": [5, 1], "value": "1/8" }, ...],
  "insulated": [[1, 2], ...],
  "exchange": [{ "face": [7, 0], "value": "1/50", "outside": 20 }, ...],
  "tol": 0.5 }
```

The model is `−div (a ∇u) + c u = f` in a solid made of tetrahedra: steady heat in a part (`u` the
temperature, `a` the conductivity, `f` the heat made per volume), or the pressure in a porous
block. `a`, `c` and `f` are the same everywhere, or are given per tetrahedron in `aCells`,
`cCells`, `fCells`.

`nodes` are the corner points `(x, y, z)`. Each entry of `tetrahedra` gives four corners in an
order with `(P₁ − P₀) · ((P₂ − P₀) × (P₃ − P₀)) > 0`. Face `i` is the one opposite corner `i`. A
face that two tetrahedra share has the same three corners in both. Every other face is on the
surface and must be listed: in `fixed` (`u = value`, plus `slope · (x, y, z)` if given), in
`inflow` (the amount that enters through the face, spread evenly over it), in `insulated`, or in
`exchange`: the face loses heat to its surroundings, or takes heat from them, and what flows in is
`value · (outside − u)`, spread over the face (Newton's law of cooling; `value` is the film
coefficient times the area of the face).

`u` holds the finite element solution (linear elements), one value per node. `flow` holds, per
tetrahedron, how much of a balanced flux `σ ≈ a ∇u` goes out through each face. From these the
checker builds the polynomials itself: the linear function with these node values, and the
simplest field with these flows and the right divergence (Raviart–Thomas, plus a part with no flow
across the faces when `c` is not 0).

The checker then tests with exact fractions everything `HyperTet.Mesh.ok` asks for, and proves
that for **every** solution `u` of the model (in the usual weak sense), the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (`Englib.Core.FiniteElement.Tet`); a face in
`exchange` adds `value` times the average of `(u − u_h)²` on it to this energy. The checker also
proves that no two tetrahedra overlap and that no two faces on the surface lie on each other
(`Englib.Core.FiniteElement.TetCover`).

## Main definitions

* `Cert.TetErrorLit`, `Cert.VerifiedTetError`, `Cert.verifyTetErrorJson`.

## Main statements

* `Cert.VerifiedTetError.energy_le`: **the energy of the error is at most `tol²`**.
* `Cert.VerifiedTetError.integral_union`: the tetrahedra do not overlap.
* `Cert.VerifiedTetGoal.within`: **a quantity of interest lies in `[lo, hi]`** (optional `goal`).

## Tags

certificate, JSON, finite elements, tetrahedra, three dimensions, error bound, a posteriori,
Prager–Synge, heat conduction
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Faces on the surface with a fixed value (untrusted): `u = value + slope · (x, y, z)`. -/
structure TetFixedLit where
  /-- The faces, as `[tetrahedron, face]`. -/
  faces : Array (Array Nat)
  /-- The value. -/
  value : RatLit
  /-- How the value changes along `x`, `y` and `z` (0 if left out). -/
  slope : Option (Array RatLit) := none
  deriving FromJson, ToJson

/-- A number given on one face of the surface (untrusted). -/
structure TetFaceLit where
  /-- The face, as `[tetrahedron, face]`. -/
  face : Array Nat
  /-- The number. -/
  value : RatLit
  deriving FromJson, ToJson

/-- A face that exchanges with its surroundings (untrusted): what flows in is
`value · (outside − u)`, spread over the face. -/
structure TetExchangeLit where
  /-- The face, as `[tetrahedron, face]`. -/
  face : Array Nat
  /-- The exchange coefficient of the whole face: for heat, a power per degree (the film
  coefficient times the area). -/
  value : RatLit
  /-- The value of `u` outside, for example the temperature of the air. -/
  outside : RatLit
  deriving FromJson, ToJson

/-- A quantity of interest and its claimed range (untrusted). The quantity is
`Q(u) = Σ ∫ (weight · u + weightSlope · ∇u)` over the tetrahedra, plus each `faceWeight` times the
average of `u` on its face. -/
structure TetGoalLit where
  /-- The weight on `u`, per tetrahedron (0 if left out). -/
  weight : Option (Array RatLit) := none
  /-- The weights on the three parts of `∇u`, per tetrahedron (0 if left out). -/
  weightSlope : Option (Array (Array RatLit)) := none
  /-- The weights on averages over faces of the surface that are not fixed. -/
  faceWeight : Option (Array TetFaceLit) := none
  /-- The finite element solution of the dual problem, one value per node. -/
  z : Array RatLit
  /-- The flows of the balanced flux of the dual problem (less `weightSlope`), per
  tetrahedron. -/
  flow : Array (Array RatLit)
  /-- The claimed bound on the energy of the error of the dual problem. -/
  tol : RatLit
  /-- Claimed lower end of the quantity. -/
  lo : RatLit
  /-- Claimed upper end of the quantity. -/
  hi : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure TetErrorLit where
  /-- Must be `"tet-error"`. -/
  kind : String
  /-- The corner points, `[x, y, z]`. -/
  nodes : Array (Array RatLit)
  /-- The tetrahedra: four indices into `nodes`. -/
  tetrahedra : Array (Array Nat)
  /-- Coefficient `a` of `−div (a ∇u)`. -/
  a : RatLit
  /-- The load. -/
  f : RatLit
  /-- The finite element solution, one value per node. -/
  u : Array RatLit
  /-- The flow of the balanced flux out through each of the four faces, per tetrahedron. -/
  flow : Array (Array RatLit)
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
  /-- `a` per tetrahedron (replaces `a`). -/
  aCells : Option (Array RatLit) := none
  /-- `c` per tetrahedron (replaces `c`). -/
  cCells : Option (Array RatLit) := none
  /-- The load per tetrahedron (replaces `f`). -/
  fCells : Option (Array RatLit) := none
  /-- The faces with a fixed value. -/
  fixed : Array TetFixedLit
  /-- The faces with a given inflow. -/
  inflow : Option (Array TetFaceLit) := none
  /-- The insulated faces, as `[tetrahedron, face]`. -/
  insulated : Option (Array (Array Nat)) := none
  /-- The faces that exchange with their surroundings. -/
  exchange : Option (Array TetExchangeLit) := none
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  /-- A quantity of interest and its claimed range (optional). -/
  goal : Option TetGoalLit := none
  deriving FromJson, ToJson

/-! ### From node values and flows to polynomials -/

/-- The polynomial `c + s · (x, y, z)`. -/
def tetLinear (c : Rat) (s : HyperTet.Pt) : HyperTet.Poly := [[[c, s.2.2], [s.2.1]], [[s.1]]]

/-- The slope of the linear function with value `v i` at corner `i` of tetrahedron `k`: the sum of
`−v i · Nᵢ / J`, with `Nᵢ` the outward vector of face `i`. -/
def tetSlope (P : Nat → HyperTet.Pt) (v : Nat → Rat) : HyperTet.Pt :=
  let J := HyperTet.Mesh.Jq (P 0) (P 1) (P 2) (P 3)
  let N (i : Nat) := HyperTet.Mesh.crossQ (P (HyperTet.fc i).1) (P (HyperTet.fc i).2.1)
    (P (HyperTet.fc i).2.2)
  let s (g : HyperTet.Pt → Rat) :=
    -(v 0 * g (N 0) + v 1 * g (N 1) + v 2 * g (N 2) + v 3 * g (N 3)) / J
  (s (·.1), s (·.2.1), s (·.2.2))

/-- The linear function with value `v i` at corner `i`. -/
def tetInterp (P : Nat → HyperTet.Pt) (v : Nat → Rat) : HyperTet.Poly :=
  let s := tetSlope P v
  tetLinear (v 0 - HyperTet.Mesh.dotQ s (P 0)) s

/-- The simplest field whose flow out through face `i` is `flow i`: `Σ 2 flowᵢ / J (x − Pᵢ)`
(Raviart–Thomas). -/
def tetRaviart (P : Nat → HyperTet.Pt) (flow : Nat → Rat) (j : Fin 3) : HyperTet.Poly :=
  let w := 2 / HyperTet.Mesh.Jq (P 0) (P 1) (P 2) (P 3)
  let x (i : Nat) := HyperTet.Mesh.coord j (P i)
  let c := -w * (flow 0 * x 0 + flow 1 * x 1 + flow 2 * x 2 + flow 3 * x 3)
  let s := w * (flow 0 + flow 1 + flow 2 + flow 3)
  tetLinear c (if j = 0 then (s, 0, 0) else if j = 1 then (0, s, 0) else (0, 0, s))

/-- A field with no flow across the four faces, whose divergence is the linear function with value
`v i` at corner `i`, less its mean: `Σ (vᵢ − vⱼ) / 4 · λᵢ λⱼ (Pⱼ − Pᵢ)` over the six edges, with
`λᵢ` the linear function that is 1 at corner `i` and 0 at the others. Its three parts, which share
the products `λᵢ λⱼ`. -/
def tetInner (P : Nat → HyperTet.Pt) (v : Nat → Rat) :
    HyperTet.Poly × HyperTet.Poly × HyperTet.Poly :=
  if v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3 then ([], [], []) else
    let lam := (Array.range 4).map fun i => tetInterp P fun m => if m = i then 1 else 0
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].foldl (fun acc (e : Nat × Nat) =>
      let p := Poly3.smul ((v e.1 - v e.2) / 4) (Poly3.mul (lam.getD e.1 []) (lam.getD e.2 []))
      let x := P e.1
      let y := P e.2
      (Poly3.add acc.1 (Poly3.smul (y.1 - x.1) p),
        Poly3.add acc.2.1 (Poly3.smul (y.2.1 - x.2.1) p),
        Poly3.add acc.2.2 (Poly3.smul (y.2.2 - x.2.2) p))) ([], [], [])

/-- The field of a tetrahedron with the given flows, whose divergence is a linear function with
value `v i` at corner `i`, up to a constant that the flows decide. -/
def tetField (P : Nat → HyperTet.Pt) (v flow : Nat → Rat) :
    HyperTet.Poly × HyperTet.Poly × HyperTet.Poly :=
  let s := tetInner P v
  (Poly3.add (tetRaviart P flow 0) s.1, Poly3.add (tetRaviart P flow 1) s.2.1,
    Poly3.add (tetRaviart P flow 2) s.2.2)

/-! ### The mesh of a certificate -/

/-- The three corners of face `i` of a tetrahedron given by its nodes, in increasing order: the
same for the two tetrahedra that share the face. -/
def tetFaceKey (t : Array Nat) (i : Nat) : Nat × Nat × Nat :=
  let a := t.getD (HyperTet.fc i).1 0
  let b := t.getD (HyperTet.fc i).2.1 0
  let c := t.getD (HyperTet.fc i).2.2 0
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

/-- For each face `(k, i)`, the face of another tetrahedron with the same corners, if there is
one. -/
def tetNeighbours (T : Array (Array Nat)) : Std.HashMap (Nat × Nat) (Nat × Nat) := Id.run do
  let mut seen : Std.HashMap (Nat × Nat × Nat) (Nat × Nat) := {}
  let mut nb : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for t in T, k in [0:T.size] do
    for i in [0:4] do
      let key := tetFaceKey t i
      if let some s := seen.get? key then
        nb := (nb.insert (k, i) s).insert s (k, i)
      else
        seen := seen.insert key (k, i)
  return nb

/-- What the surface faces of a certificate say, and which faces are shared. -/
structure TetFaces where
  /-- The other side of each shared face. -/
  nbr : Std.HashMap (Nat × Nat) (Nat × Nat)
  /-- The fixed faces and their values. -/
  fixed : Std.HashMap (Nat × Nat) HyperTet.Poly
  /-- The faces with a given inflow (0 for insulated ones). -/
  inflow : Std.HashMap (Nat × Nat) Rat
  /-- The faces that exchange: the coefficient, and the coefficient times the value outside. -/
  exchange : Std.HashMap (Nat × Nat) (Rat × Rat)

/-- A face from its JSON pair. -/
def tetFaceOf (f : Array Nat) : Nat × Nat := (f.getD 0 0, f.getD 1 0)

/-- The faces of a certificate. -/
def tetFaces (c : TetErrorLit) : TetFaces :=
  { nbr := tetNeighbours c.tetrahedra,
    fixed := c.fixed.foldl (fun m g =>
      let s := g.slope.getD #[]
      let x (j : Nat) := (s.getD j ⟨0, 1⟩).toRat
      let p := tetLinear g.value.toRat (x 0, x 1, x 2)
      g.faces.foldl (fun m f => m.insert (tetFaceOf f) p) m) {},
    inflow := (c.inflow.getD #[]).foldl (fun m f => m.insert (tetFaceOf f.face) f.value.toRat)
      ((c.insulated.getD #[]).foldl (fun m f => m.insert (tetFaceOf f) 0) {}),
    exchange := (c.exchange.getD #[]).foldl (fun m f =>
      let h := f.value.toRat
      m.insert (tetFaceOf f.face) (h, h * f.outside.toRat)) {} }

/-- The kind of a face: shared, given inflow, fixed, exchange, or 4 when the certificate says
nothing. -/
def TetFaces.kind (F : TetFaces) (x : Nat × Nat) : Nat :=
  if F.nbr.contains x then 0 else if F.inflow.contains x then 1
  else if F.fixed.contains x then 2 else if F.exchange.contains x then 3 else 4

/-- A list of numbers per tetrahedron: the given one, or the same number for each. -/
def tetCells (n : Nat) (A : Option (Array RatLit)) (d : RatLit) : Array Rat :=
  match A with
  | some A => A.map RatLit.toRat
  | none => Array.replicate n d.toRat

/-- The corners of each tetrahedron. -/
def tetCorners (c : TetErrorLit) : Array (Array HyperTet.Pt) :=
  let pts : Array HyperTet.Pt := c.nodes.map fun q =>
    ((q.getD 0 ⟨0, 1⟩).toRat, (q.getD 1 ⟨0, 1⟩).toRat, (q.getD 2 ⟨0, 1⟩).toRat)
  c.tetrahedra.map fun t => t.map fun j => pts.getD j (0, 0, 0)

/-- The values at the corners of each tetrahedron, from the node values. -/
def tetValues (T : Array (Array Nat)) (u : Array RatLit) : Array (Array Rat) :=
  let U := u.map RatLit.toRat
  T.map fun t => t.map fun j => U.getD j 0

/-- The mesh described by a certificate. -/
def tetMeshOf (c : TetErrorLit) : HyperTet.Mesh :=
  let n := c.tetrahedra.size
  let cor := tetCorners c
  let p := fun k i => (cor.getD k #[]).getD i (0, 0, 0)
  let F := tetFaces c
  let A := tetCells n c.aCells c.a
  let C := tetCells n c.cCells (c.c.getD ⟨0, 1⟩)
  let L := tetCells n c.fCells c.f
  let V := tetValues c.tetrahedra c.u
  let v := fun k i => (V.getD k #[]).getD i 0
  let W := c.flow.map fun r => r.map RatLit.toRat
  let w := fun k i => (W.getD k #[]).getD i 0
  let U := (Array.range n).map fun k => tetInterp (p k) (v k)
  let S := (Array.range n).map fun k =>
    let c := C.getD k 0
    tetField (p k) (fun i => c * v k i) (w k)
  let K := (Array.range n).map fun k => (Array.range 4).map fun i => F.kind (k, i)
  { n := n, p := p, a := fun k => A.getD k 0, c := fun k => C.getD k 0,
    f := fun k => [[[L.getD k 0]]], uh := fun k => U.getD k [],
    s := fun k j => let s := S.getD k ([], [], []); if j = 0 then s.1 else if j = 1 then s.2.1
      else s.2.2,
    g := fun k i => F.fixed.getD (k, i) [], inflow := fun k i => match F.exchange.get? (k, i) with
      | some e => e.2
      | none => F.inflow.getD (k, i) 0,
    h := fun k i => (F.exchange.getD (k, i) (0, 0)).1,
    nbr := fun k i => F.nbr.getD (k, i) (0, 0), kind := fun k i => (K.getD k #[]).getD i 4,
    l := fun _ _ => [] }

/-- A checked certificate. -/
structure VerifiedTetError where
  /-- The mesh. -/
  M : HyperTet.Mesh
  /-- The bound on the energy norm of the error. -/
  tol : Rat
  /-- **Proof**: the checks of `HyperTet.Mesh.ok`, run on several cores. -/
  ok : M.okPar = true
  /-- **Proof**: `η² ≤ tol²`, with `η²` rounded up (`eta2Par`). -/
  bound : M.eta2Par ≤ tol ^ 2
  /-- **Proof**: no two tetrahedra overlap, and there is no hidden crack. -/
  cover : M.coverOk = true

/-- Check each tetrahedron and face of a mesh and say which one fails (for messages). -/
def tetCellErrors (what : String) (M : HyperTet.Mesh) : Except String Unit := do
  for k in [0:M.n] do
    unless decide (0 < HyperTet.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3)) do
      throw s!"{what}tetrahedron {k}: exchange two of its corners (its signed volume must be \
        above 0)"
    unless decide (0 < M.a k) do throw s!"{what}a: must be above 0 (tetrahedron {k})"
    unless decide (0 ≤ M.c k) do throw s!"{what}c: must be at least 0 (tetrahedron {k})"
    unless Poly3.isZero (M.bal k) do
      throw s!"{what}tetrahedron {k}: the flows do not balance the load (their sum must be the \
        integral of c u − f)"
    for i in [0:4] do
      unless M.faceOk k i do
        throw <| match M.kind k i with
          | 0 => s!"{what}tetrahedron {k}, face {i}: the flow through this shared face differs \
              on its two sides"
          | 1 => s!"{what}tetrahedron {k}, face {i}: the flow through this face is not the given \
              inflow (0 for an insulated face)"
          | 2 => s!"{what}tetrahedron {k}, face {i}: the solution differs from the value given on \
              this fixed face"
          | 3 => s!"{what}tetrahedron {k}, face {i}: the exchange coefficient must be above 0"
          | _ => s!"{what}tetrahedron {k}, face {i}: no other tetrahedron shares this face, and \
              it is listed neither in fixed, nor in inflow, nor in insulated, nor in exchange"

/-- Check that every row has the given length and holds fractions. -/
def checkRows (nm : String) (A : Array (Array RatLit)) (len : Nat) : Except String Unit := do
  for r in A, k in [0:A.size] do checkVector s!"{nm}[{k}]" r len

/-- Check that a pair names a face of one of `n` tetrahedra. -/
def checkTetFace (nm : String) (n : Nat) (f : Array Nat) : Except String Unit :=
  if f.size = 2 && f.getD 0 n < n && f.getD 1 4 < 4 then pure ()
  else throw s!"{nm}: {f} is not a face [tetrahedron, face] with face 0, 1, 2 or 3"

/-- Check that no face on the surface is listed twice, or is shared. -/
def checkTetSurface (c : TetErrorLit) : Except String Unit := do
  let nb := tetNeighbours c.tetrahedra
  let mut seen : Std.HashMap (Nat × Nat) Unit := {}
  let all := c.fixed.flatMap (·.faces) ++ (c.inflow.getD #[]).map (·.face) ++
    c.insulated.getD #[] ++ (c.exchange.getD #[]).map (·.face)
  for f in all do
    let x := tetFaceOf f
    if nb.contains x then
      throw s!"face {f}: another tetrahedron shares it, so it is not on the surface"
    if seen.contains x then throw s!"face {f}: listed twice (fixed, inflow, insulated, exchange)"
    seen := seen.insert x ()

/-- Check the shape of a raw certificate: every list has the right length, every fraction is a
fraction, every index exists, and no face of the surface is listed twice. -/
def checkTetLit (c : TetErrorLit) : Except String Unit := do
  checkVector "a" #[c.a] 1
  checkVector "f" #[c.f] 1
  checkVector "tol" #[c.tol] 1
  if let some x := c.c then checkVector "c" #[x] 1
  checkRows "nodes" c.nodes 3
  let n := c.tetrahedra.size
  if n = 0 then throw "tetrahedra: need at least one tetrahedron"
  for t in c.tetrahedra, k in [0:n] do
    unless t.size = 4 do throw s!"tetrahedra[{k}]: need 4 corners, got {t.size}"
    for j in t do
      unless j < c.nodes.size do throw s!"tetrahedra[{k}]: no node {j}"
  checkVector "u" c.u c.nodes.size
  unless c.flow.size = n do
    throw s!"flow: need {n} rows (one per tetrahedron), got {c.flow.size}"
  checkRows "flow" c.flow 4
  for (nm, A) in [("aCells", c.aCells), ("cCells", c.cCells), ("fCells", c.fCells)] do
    if let some A := A then checkVector nm A n
  for g in c.fixed do
    checkVector "fixed.value" #[g.value] 1
    if let some s := g.slope then checkVector "fixed.slope" s 3
    for f in g.faces do checkTetFace "fixed" n f
  for f in c.inflow.getD #[] do
    checkVector "inflow.value" #[f.value] 1
    checkTetFace "inflow" n f.face
  for f in c.insulated.getD #[] do checkTetFace "insulated" n f
  for f in c.exchange.getD #[] do
    checkVector "exchange: value, outside" #[f.value, f.outside] 2
    checkTetFace "exchange" n f.face
  checkTetSurface c

/-- Say which two tetrahedra overlap, or meet in a hidden crack (for messages). -/
def tetCoverErrors (M : HyperTet.Mesh) : Except String Unit := do
  for (k, k') in HyperTet.Mesh.pairs (M.gridEntries M.gridStep) [] do
    unless M.sep k k' do
      throw s!"tetrahedra {k'} and {k} overlap (no plane separates them)"
    unless M.apart k k' do
      throw s!"tetrahedra {k'} and {k}: a face of one lies on a face of the other, but they do \
        not have the same three corners there (a hidden crack; make the two meshes match)"

/-- Validate a raw `tet-error` certificate. -/
def verifyTetError (c : TetErrorLit) : Except String VerifiedTetError := do
  unless c.kind = "tet-error" do throw s!"kind: expected \"tet-error\", got \"{c.kind}\""
  checkTetLit c
  let M := tetMeshOf c
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  -- The checks on every tetrahedron, on several cores; the messages only when one fails.
  unless M.okPar do
    tetCellErrors "" M
    throw "the check failed"
  unless M.coverOk do
    tetCoverErrors M
    throw "the check failed"
  let e2 := M.eta2Par
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : M.okPar = true ∧ M.eta2Par ≤ tol ^ 2 ∧ M.coverOk = true then
    return ⟨M, tol, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-- A checked quantity of interest. -/
structure VerifiedTetGoal where
  /-- The checked certificate. -/
  V : VerifiedTetError
  /-- The weight on `u`, per tetrahedron. -/
  w0 : Nat → HyperTet.Poly
  /-- The weights on `∇u`, per tetrahedron. -/
  w : Nat → Fin 3 → HyperTet.Poly
  /-- The weights on the averages of `u` over the faces that are not fixed. -/
  ws : Nat → Nat → Rat
  /-- The dual solution. -/
  zh : Nat → HyperTet.Poly
  /-- The dual flux. -/
  ds : Nat → Fin 3 → HyperTet.Poly
  /-- The bound for the dual problem. -/
  tolD : Rat
  /-- Lower end. -/
  lo : Rat
  /-- Upper end. -/
  hi : Rat
  /-- **Proof**: the bound of the first problem is above 0. -/
  tol_pos : 0 < V.tol
  /-- **Proof**: the bound of the dual problem is above 0. -/
  tolD_pos : 0 < tolD
  /-- **Proof**: the checks of the dual problem. -/
  okD : (V.M.withDual w0 w ws zh ds).okPar = true
  /-- **Proof**: the energy bound of the dual problem (rounded up, `eta2Par`). -/
  boundD : (V.M.withDual w0 w ws zh ds).eta2Par ≤ tolD ^ 2
  /-- **Proof**: the range holds the estimate (rounded down and rounded up) with room
  `tol · tolD` on both sides. -/
  range : lo ≤ V.M.goalDownPar (V.M.withDual w0 w ws zh ds) - V.tol * tolD ∧
    V.M.goalUpPar (V.M.withDual w0 w ws zh ds) + V.tol * tolD ≤ hi

/-- Validate the `goal` of a raw `tet-error` certificate; `none` when it has none. -/
def verifyTetGoal (c : TetErrorLit) (V : VerifiedTetError) :
    Except String (Option VerifiedTetGoal) := do
  let some g := c.goal | return none
  let M := V.M
  let n := M.n
  if let some A := g.weight then checkVector "goal.weight" A n
  if let some A := g.weightSlope then
    unless A.size = n do throw s!"goal.weightSlope: need {n} rows, got {A.size}"
    checkRows "goal.weightSlope" A 3
  for f in g.faceWeight.getD #[] do
    checkVector "goal.faceWeight.value" #[f.value] 1
    checkTetFace "goal.faceWeight" n f.face
    let kd := M.kind (tetFaceOf f.face).1 (tetFaceOf f.face).2
    unless kd = 1 ∨ kd = 3 do
      throw s!"goal.faceWeight: face {f.face} is not listed in inflow, insulated or exchange"
  checkVector "goal.z" g.z c.nodes.size
  unless g.flow.size = n do
    throw s!"goal.flow: need {n} rows (one per tetrahedron), got {g.flow.size}"
  checkRows "goal.flow" g.flow 4
  checkVector "goal: tol, lo, hi" #[g.tol, g.lo, g.hi] 3
  let W0 := tetCells n g.weight ⟨0, 1⟩
  let W := (g.weightSlope.getD #[]).map fun r => r.map RatLit.toRat
  let WS := (g.faceWeight.getD #[]).foldl (fun m f => m.insert (tetFaceOf f.face) f.value.toRat)
    ({} : Std.HashMap (Nat × Nat) Rat)
  let Z := tetValues c.tetrahedra g.z
  let z := fun k i => (Z.getD k #[]).getD i 0
  let R := g.flow.map fun r => r.map RatLit.toRat
  let r := fun k i => (R.getD k #[]).getD i 0
  let ZH := (Array.range n).map fun k => tetInterp (M.p k) (z k)
  let slope := fun k (j : Fin 3) => (W.getD k #[]).getD j.val 0
  let S := (Array.range n).map fun k =>
    let c := M.c k
    let s := tetField (M.p k) (fun i => c * z k i) (r k)
    (Poly3.add s.1 [[[slope k 0]]], Poly3.add s.2.1 [[[slope k 1]]],
      Poly3.add s.2.2 [[[slope k 2]]])
  let w0 : Nat → HyperTet.Poly := fun k => [[[W0.getD k 0]]]
  let w : Nat → Fin 3 → HyperTet.Poly := fun k j => [[[slope k j]]]
  let ws := fun k i => WS.getD (k, i) 0
  let zh := fun k => ZH.getD k []
  let ds : Nat → Fin 3 → HyperTet.Poly := fun k j =>
    let s := S.getD k ([], [], [])
    if j = 0 then s.1 else if j = 1 then s.2.1 else s.2.2
  let D := M.withDual w0 w ws zh ds
  unless D.okPar do
    tetCellErrors "goal: dual problem, " D
    throw "goal: the dual problem fails its checks"
  let tolD := g.tol.toRat
  unless decide (0 < tolD) do throw "goal.tol: must be above 0"
  unless decide (0 < V.tol) do throw "tol: must be above 0"
  let e2 := D.eta2Par
  unless decide (e2 ≤ tolD ^ 2) do
    throw s!"goal: the error of the dual problem may exceed goal.tol: the smallest that can be \
      proved is about {showDecUp (plateSqrtUp e2) 9}"
  let est := M.goalDownPar D
  let up := M.goalUpPar D
  let lo := g.lo.toRat
  let hi := g.hi.toRat
  let half := V.tol * tolD
  unless decide (lo ≤ est - half ∧ up + half ≤ hi) do
    throw s!"goal: the range may be too narrow: the estimate is {showDec est 9} and the proved \
      half-width is {showDecUp half 9}, so the smallest range is [{showDec (est - half) 9}, \
      {showDecUp (up + half) 9}]"
  if h : 0 < V.tol ∧ 0 < tolD ∧ (V.M.withDual w0 w ws zh ds).okPar = true ∧
      (V.M.withDual w0 w ws zh ds).eta2Par ≤ tolD ^ 2 ∧
      (lo ≤ V.M.goalDownPar (V.M.withDual w0 w ws zh ds) - V.tol * tolD ∧
        V.M.goalUpPar (V.M.withDual w0 w ws zh ds) + V.tol * tolD ≤ hi) then
    return some ⟨V, w0, w, ws, zh, ds, tolD, lo, hi, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else
    throw "goal: the check failed"

/-- `verifyTetError` of a certificate's JSON value. -/
def verifyTetErrorOfJson (j : Json) : Except String VerifiedTetError := do
  let c ← fromJson? (α := TetErrorLit) j
  verifyTetError c

/-- Parse a JSON string and `verifyTetError` it. -/
def verifyTetErrorJson (s : String) : Except String VerifiedTetError := do
  let j ← Json.parse s
  verifyTetErrorOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreTetError

open Englib.Run Englib.Cert

/-- Checks `tet-error` certificates. -/
def checkTetError : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := TetErrorLit) j)
  let V ← verifyTetError lit
  let G ← verifyTetGoal lit V
  let goal := match G with
    | some G => s!"; for every solution, the quantity of interest lies in [{showDec G.lo 9}, \
        {showDecUp G.hi 9}]"
    | none => ""
  let exch := if (lit.exchange.getD #[]).isEmpty then "" else
    " plus the exchange coefficient times the average of (u − u_h)² on each face that exchanges"
  pure ("error-bounded",
    s!"  (the energy of the error of every solution, \
      Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²){exch}, is at most {showDecUp V.tol 9}², \
      on {V.M.n} tetrahedra{goal}; ",
    ["the equation -div (a ∇u) + c u = f, its constants, its load, its fixed values, its \
        inflows and its exchange with the surroundings are the right model",
      "the solid made of the tetrahedra has the right shape (the checker proves that they do \
        not overlap and that no two surface faces lie on each other, but not that they match the \
        drawing of the part)",
      "the true solution has a slope of finite energy and solves the model in the weak sense; \
        its slope may grow without limit near edges and corners",
      "the bound is on the energy of the error, not on the error at each point; a \
        quantity of interest (goal) is an integral or an average, never the value at one point",
      "with a goal: the dual problem has a solution of the same kind"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tet-error", check := checkTetError }]

end Englib.Cert.Kinds.CoreTetError

/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTetGoal.Defs
public import Englib.Cert.Core.FiniteElement.ElasticBrickError
public import Englib.Cert.Core.FiniteElement.TetError

/-!
# Certificates: the error of a 3D elasticity solution on a mesh of tetrahedra

```json
{ "kind": "elastic-tet-error",
  "nodes": [[0, 0, 0], ...],
  "tetrahedra": [[0, 1, 2, 3], ...],
  "materials": [[[c11, ..., c16], ..., [c61, ..., c66]]],
  "u": [[ux, uy, uz], ...],
  "stress": [[[sxx, syy, szz, syz, sxz, sxy], ... (4 corners)], ...],
  "fixed": [{ "faces": [[0, 3], ...], "parts": "xyz" }],
  "forces": [{ "face": [5, 1], "value": [0, 0, "-1/8"] }, ...],
  "free": [[1, 2], ...],
  "tol": 0.5 }
```

The model is 3D linear elasticity with small displacements in a solid made of tetrahedra. Each one
has a linear material, the stiffness `C` (stress `= C` strain, in Voigt's notation with the order
`xx, yy, zz, yz, xz, xy` and the shear strains `γ = 2 ε`). `materials` lists the stiffnesses;
`material` gives the one of each tetrahedron (the first if left out). Loads: `b` is a force per
unit of volume (`bCells`: per tetrahedron), `forces` the whole force on a face, spread evenly over
it. `prestress` gives, per tetrahedron, six numbers `l` such that the stress is `C ε − l`: for a
part heated by `T`, `l = C α T`.

`nodes`, `tetrahedra` and the faces are as in `tet-error`: face `i` is opposite corner `i`. Every
face on the surface must be listed: in `fixed` (the named `parts` of the displacement equal
`value`, 0 if left out, plus `slope · (x, y, z)` if given), in `forces`, in both (a force along the
parts that are not fixed), or in `free`.

`u` holds the finite element displacement (linear elements), three numbers per node. `stress` holds
a balanced stress `σ̂ ≈ C ε(u_h)`, built by the producer: six numbers at each of the four corners of
each tetrahedron, linear in between. The producer cuts each tetrahedron of the solver into four to
find one (Johnson–Mercier); the certificate holds the finer mesh, on which the displacement is the
same function.

The checker tests with exact fractions that each `C` is invertible with a positive definite inverse,
that `σ̂ − l` balances the load in every tetrahedron, that its traction is the same seen from both
sides of every shared face, and that on the surface each part of the displacement is fixed or the
traction carries the force. Then it proves that for **every** true displacement `u` (in the usual
weak sense), the energy of the error `Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `tol²`
(`Englib.Core.FiniteElement.ElasTet`). It also checks that no two tetrahedra overlap and that there
is no hidden crack (`Englib.Core.FiniteElement.TetCover`).

With `goal`, it proves a range for a number a designer asks for: `Σ ∫ (volumeWeight · u +
strainWeight · ε(u) + stressWeight · σ)` with `σ = C ε(u) − l`, plus each `faceWeight` times the
average of `u` on a face (`Englib.Core.FiniteElement.ElasTetGoal`).

## Main definitions

* `Cert.ElasticTetLit`, `Cert.VerifiedElasticTet`, `Cert.verifyElasticTet`.
* `Cert.VerifiedElasticTetGoal`, `Cert.verifyElasticTetGoal`.

## Tags

certificate, JSON, finite elements, tetrahedra, elasticity, stress, error bound, a posteriori,
constitutive relation error, Prager–Synge, thermal expansion
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Faces on the surface where parts of the displacement are fixed (untrusted). -/
structure ElasticTetFixedLit where
  /-- The faces, as `[tetrahedron, face]`. -/
  faces : Array (Array Nat)
  /-- The fixed parts: letters among `x`, `y`, `z`. -/
  parts : String
  /-- The displacement there, `[gx, gy, gz]` (0 if left out). -/
  value : Option (Array RatLit) := none
  /-- How it changes along `x`, `y`, `z`: three rows of three, one row per part (0 if left out). -/
  slope : Option (Array (Array RatLit)) := none
  deriving FromJson, ToJson

/-- Three numbers given on one face of the surface (untrusted). -/
structure ElasticTetFaceLit where
  /-- The face, as `[tetrahedron, face]`. -/
  face : Array Nat
  /-- The numbers, along `x`, `y`, `z`. -/
  value : Array RatLit
  deriving FromJson, ToJson

/-- A quantity of interest and its claimed range (untrusted). -/
structure ElasticTetGoalLit where
  /-- The weights on the displacement, per tetrahedron `[wx, wy, wz]` (0 if left out). -/
  volumeWeight : Option (Array (Array RatLit)) := none
  /-- The weights on the strain, per tetrahedron, six numbers (0 if left out). -/
  strainWeight : Option (Array (Array RatLit)) := none
  /-- The weights on the stress `C ε(u) − l`, per tetrahedron, six numbers (0 if left out). -/
  stressWeight : Option (Array (Array RatLit)) := none
  /-- The weights on averages of the displacement over faces. -/
  faceWeight : Option (Array ElasticTetFaceLit) := none
  /-- The finite element solution of the dual problem, per node. -/
  z : Array (Array RatLit)
  /-- The balanced stress of the dual problem, at the corners of each tetrahedron. -/
  stress : Array (Array (Array RatLit))
  /-- The claimed bound on the energy of the error of the dual problem. -/
  tol : RatLit
  /-- Claimed lower end of the quantity. -/
  lo : RatLit
  /-- Claimed upper end of the quantity. -/
  hi : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure ElasticTetLit where
  /-- Must be `"elastic-tet-error"`. -/
  kind : String
  /-- The corner points, `[x, y, z]`. -/
  nodes : Array (Array RatLit)
  /-- The tetrahedra: four indices into `nodes`. -/
  tetrahedra : Array (Array Nat)
  /-- The stiffnesses, each six rows of six (Voigt's notation). -/
  materials : Array (Array (Array RatLit))
  /-- The material of each tetrahedron, an index into `materials` (0 if left out). -/
  material : Option (Array Nat) := none
  /-- The load per unit of volume, `[bx, by, bz]` (0 if left out). -/
  b : Option (Array RatLit) := none
  /-- The load per tetrahedron (replaces `b`). -/
  bCells : Option (Array (Array RatLit)) := none
  /-- The load on the strain `l`, per tetrahedron, six numbers (0 if left out). -/
  prestress : Option (Array (Array RatLit)) := none
  /-- The displacement per node, `[ux, uy, uz]`. -/
  u : Array (Array RatLit)
  /-- The balanced stress at the four corners of each tetrahedron, six numbers each. -/
  stress : Array (Array (Array RatLit))
  /-- The faces where parts of the displacement are fixed. -/
  fixed : Array ElasticTetFixedLit
  /-- The faces with a force. -/
  forces : Option (Array ElasticTetFaceLit) := none
  /-- The faces with neither. -/
  free : Option (Array (Array Nat)) := none
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  /-- A quantity of interest and its claimed range (optional). -/
  goal : Option ElasticTetGoalLit := none
  deriving FromJson, ToJson

/-! ### The mesh of a certificate -/

/-- Entry `(i, j)` of a table of numbers, 0 where missing. -/
def entry2 (A : Array (Array Rat)) (i j : Nat) : Rat := (A.getD i #[]).getD j 0

/-- A table of numbers as fractions. -/
def rows2 (A : Array (Array RatLit)) : Array (Array Rat) := A.map fun r => r.map RatLit.toRat

/-- The linear functions with given values at the four corners of each tetrahedron: for each
tetrahedron `k`, one polynomial for each of `m` parts; `v k i j` is part `j` at corner `i`.
Computed on several cores. -/
def tetLinears (n m : Nat) (p : Nat → Nat → HyperTet.Pt) (v : Nat → Nat → Nat → Rat) :
    Array (Array HyperTet.Poly) :=
  (Par.map Par.chunkSize (fun k => (Array.range m).map fun j => tetInterp (p k) fun i => v k i j)
    (List.range n)).toArray

/-- The displacement polynomials from the node values. -/
def elasTetDisp (T : Array (Array Nat)) (p : Nat → Nat → HyperTet.Pt) (u : Array (Array RatLit)) :
    Array (Array HyperTet.Poly) :=
  let U := rows2 u
  tetLinears T.size 3 p fun k i j => entry2 U ((T.getD k #[]).getD i 0) j

/-- The stress polynomials from the values at the corners. -/
def elasTetStress (p : Nat → Nat → HyperTet.Pt) (s : Array (Array (Array RatLit))) :
    Array (Array HyperTet.Poly) :=
  let S := s.map rows2
  tetLinears S.size 6 p fun k i j => entry2 (S.getD k #[]) i j

/-- Polynomial `j` of tetrahedron `k` in a table. -/
def polyAt (A : Array (Array HyperTet.Poly)) (k j : Nat) : HyperTet.Poly := (A.getD k #[]).getD j []

/-- A table of numbers as constant polynomials; the empty polynomial where nothing is given. -/
def constPolys (A : Array (Array Rat)) : Array (Array HyperTet.Poly) :=
  A.map fun r => r.map fun x => if x = 0 then [] else [[[x]]]

/-- What the surface faces of a certificate say, and which faces are shared. -/
structure ElasTetFaces where
  /-- The other side of each shared face. -/
  nbr : Std.HashMap (Nat × Nat) (Nat × Nat)
  /-- The fixed parts and the displacement there. -/
  fixed : Std.HashMap (Nat × Nat) (String × Array HyperTet.Poly)
  /-- The force on the other faces (0 for free ones). -/
  force : Std.HashMap (Nat × Nat) (Array Rat)

/-- The faces of a certificate. -/
def elasTetFaces (c : ElasticTetLit) : ElasTetFaces :=
  { nbr := tetNeighbours c.tetrahedra,
    fixed := c.fixed.foldl (fun m g =>
      let v := (g.value.getD #[]).map RatLit.toRat
      let s := rows2 (g.slope.getD #[])
      let P := (Array.range 3).map fun a =>
        tetLinear (v.getD a 0) (entry2 s a 0, entry2 s a 1, entry2 s a 2)
      g.faces.foldl (fun m f => m.insert (tetFaceOf f) (g.parts, P)) m) {},
    force := (c.forces.getD #[]).foldl
      (fun m f => m.insert (tetFaceOf f.face) (f.value.map RatLit.toRat))
      ((c.free.getD #[]).foldl (fun m f => m.insert (tetFaceOf f) #[]) {}) }

/-- The kind of a face: shared, on the surface, or 2 when the certificate says nothing. -/
def ElasTetFaces.kind (F : ElasTetFaces) (x : Nat × Nat) : Nat :=
  if F.nbr.contains x then 0 else if F.fixed.contains x || F.force.contains x then 1 else 2

/-- The letter of an axis. -/
def axisLetter (a : Nat) : Char := if a = 0 then 'x' else if a = 1 then 'y' else 'z'

/-- The mesh described by a certificate. -/
def elasTetMeshOf (c : ElasticTetLit) : ElasTet.Mesh :=
  let n := c.tetrahedra.size
  let pts : Array HyperTet.Pt := c.nodes.map fun q =>
    ((q.getD 0 ⟨0, 1⟩).toRat, (q.getD 1 ⟨0, 1⟩).toRat, (q.getD 2 ⟨0, 1⟩).toRat)
  let cor := c.tetrahedra.map fun t => t.map fun j => pts.getD j (0, 0, 0)
  let p := fun k i => (cor.getD k #[]).getD i (0, 0, 0)
  let F := elasTetFaces c
  let mats := c.materials.map fun m => elasMatOf (mat6Of m)
  let mt (j : Nat) := mats.getD j ⟨#[], #[], #[], #[]⟩
  let idx := c.material.getD #[]
  let B := constPolys <| match c.bCells with
    | some A => rows2 A
    | none => Array.replicate n ((c.b.getD #[]).map RatLit.toRat)
  let Lp := constPolys (rows2 (c.prestress.getD #[]))
  let U := elasTetDisp c.tetrahedra p c.u
  let S := elasTetStress p c.stress
  let K := (Array.range n).map fun k => (Array.range 4).map fun i => F.kind (k, i)
  { n := n, m := c.materials.size, p := p, mat := fun k => idx.getD k 0,
    C := fun j => tab6 (mt j).C, S := fun j => tab6 (mt j).S, L := fun j => tab6 (mt j).L,
    D := fun j i => (mt j).D.getD i 0, b := polyAt B, u := polyAt U, s := polyAt S,
    l := polyAt Lp, g := fun k i a => (F.fixed.getD (k, i) ("", #[])).2.getD a [],
    t := fun k i a => (F.force.getD (k, i) #[]).getD a 0,
    nbr := fun k i => F.nbr.getD (k, i) (0, 0), kind := fun k i => (K.getD k #[]).getD i 2,
    fix := fun k i a => (F.fixed.getD (k, i) ("", #[])).1.toList.contains (axisLetter a) }

/-- A checked certificate. -/
structure VerifiedElasticTet where
  /-- The model. -/
  M : ElasTet.Mesh
  /-- The bound on the energy norm of the error. -/
  tol : Rat
  /-- **Proof**: the checks of `ElasTet.Mesh.ok`, run on several cores. -/
  ok : M.okPar = true
  /-- **Proof**: `η² ≤ tol²`, with `η²` rounded up (`eta2Par`). -/
  bound : M.eta2Par ≤ tol ^ 2
  /-- **Proof**: no two tetrahedra overlap, and there is no hidden crack. -/
  cover : M.shape.coverOk = true

/-- Check each tetrahedron and face and say which one fails (for messages). -/
def elasTetErrors (what : String) (M : ElasTet.Mesh) : Except String Unit := do
  for j in [0:M.m] do
    unless M.matOk j do
      throw s!"{what}materials[{j}]: the stiffness must be symmetric and positive definite (its \
        inverse is checked exactly, with an LDLᵀ factorisation)"
  for k in [0:M.n] do
    unless decide (0 < HyperTet.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3)) do
      throw s!"{what}tetrahedron {k}: exchange two of its corners (its signed volume must be \
        above 0)"
    for a in [0:3] do
      unless Poly3.isZero (M.bal k a) do
        throw s!"{what}tetrahedron {k}: the stress does not balance the load along {axisLetter a}"
    for i in [0:4] do
      unless M.faceOk k i do
        throw <| match M.kind k i with
          | 0 => s!"{what}tetrahedron {k}, face {i}: the traction of the stress on this shared \
              face differs on its two sides"
          | 1 => s!"{what}tetrahedron {k}, face {i}: on this face of the surface, a fixed part of \
              the displacement differs from its value, or the traction of the stress does not \
              carry the force given (0 on a free face)"
          | _ => s!"{what}tetrahedron {k}, face {i}: no other tetrahedron shares this face, and \
              it is listed neither in fixed, nor in forces, nor in free"

/-- Check that no face on the surface is shared or listed in a way that can be misread. -/
def checkElasTetSurface (c : ElasticTetLit) : Except String Unit := do
  let nb := tetNeighbours c.tetrahedra
  let once (what : String) (seen : Std.HashMap (Nat × Nat) String) (f : Array Nat) (v : String) :
      Except String (Std.HashMap (Nat × Nat) String) := do
    let x := tetFaceOf f
    if nb.contains x then
      throw s!"face {f}: another tetrahedron shares it, so it is not on the surface"
    if seen.contains x then throw s!"face {f}: listed twice in {what}"
    return seen.insert x v
  let mut fixed : Std.HashMap (Nat × Nat) String := {}
  for g in c.fixed do
    for f in g.faces do fixed ← once "fixed" fixed f g.parts
  let mut force : Std.HashMap (Nat × Nat) String := {}
  for f in c.forces.getD #[] do
    force ← once "forces" force f.face ""
    if let some parts := fixed.get? (tetFaceOf f.face) then
      for a in [0:3] do
        if parts.toList.contains (axisLetter a) && (f.value.getD a ⟨0, 1⟩).toRat != 0 then
          throw s!"forces: face {f.face}: the displacement along {axisLetter a} is fixed there, \
            so the force along it cannot be given"
  for f in c.free.getD #[] do
    force ← once "forces and free" force f ""
    if fixed.contains (tetFaceOf f) then throw s!"face {f}: listed in fixed and in free"

/-- Check a stress: six numbers at the four corners of each of `n` tetrahedra. -/
def checkTetStress (nm : String) (A : Array (Array (Array RatLit))) (n : Nat) :
    Except String Unit := do
  unless A.size = n do throw s!"{nm}: need {n} entries (one per tetrahedron), got {A.size}"
  for S in A, k in [0:n] do
    unless S.size = 4 do throw s!"{nm}[{k}]: need 4 corners, got {S.size}"
    checkRows s!"{nm}[{k}]" S 6

/-- Check a table with one row of `m` numbers per tetrahedron. -/
def checkTetRows (nm : String) (A : Option (Array (Array RatLit))) (n m : Nat) :
    Except String Unit := do
  if let some A := A then
    unless A.size = n do throw s!"{nm}: need {n} rows (one per tetrahedron), got {A.size}"
    checkRows nm A m

/-- Validate a raw `elastic-tet-error` certificate. -/
def verifyElasticTet (c : ElasticTetLit) : Except String VerifiedElasticTet := do
  unless c.kind = "elastic-tet-error" do
    throw s!"kind: expected \"elastic-tet-error\", got \"{c.kind}\""
  checkVector "tol" #[c.tol] 1
  checkRows "nodes" c.nodes 3
  let n := c.tetrahedra.size
  if n = 0 then throw "tetrahedra: need at least one tetrahedron"
  for t in c.tetrahedra, k in [0:n] do
    unless t.size = 4 do throw s!"tetrahedra[{k}]: need 4 corners, got {t.size}"
    for j in t do
      unless j < c.nodes.size do throw s!"tetrahedra[{k}]: no node {j}"
  if c.materials.size = 0 then throw "materials: need at least one stiffness"
  for m in c.materials, j in [0:c.materials.size] do checkMat6 s!"materials[{j}]" m
  if let some A := c.material then
    unless A.size = n do throw s!"material: need {n} indices (one per tetrahedron), got {A.size}"
    for j in A, k in [0:n] do
      unless j < c.materials.size do throw s!"material[{k}]: no material {j}"
  if let some B := c.b then checkVector "b" B 3
  checkTetRows "bCells" c.bCells n 3
  checkTetRows "prestress" c.prestress n 6
  unless c.u.size = c.nodes.size do
    throw s!"u: need {c.nodes.size} rows (one per node), got {c.u.size}"
  checkRows "u" c.u 3
  checkTetStress "stress" c.stress n
  for g in c.fixed do
    unless g.parts ≠ "" && g.parts.toList.all ("xyz".toList.contains ·) do
      throw s!"fixed.parts: expected letters among x, y, z, got \"{g.parts}\""
    if let some v := g.value then checkVector "fixed.value" v 3
    if let some s := g.slope then
      unless s.size = 3 do throw s!"fixed.slope: need 3 rows, got {s.size}"
      checkRows "fixed.slope" s 3
    for f in g.faces do checkTetFace "fixed" n f
  for f in c.forces.getD #[] do
    checkVector "forces.value" f.value 3
    checkTetFace "forces" n f.face
  for f in c.free.getD #[] do checkTetFace "free" n f
  checkElasTetSurface c
  let M := elasTetMeshOf c
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  unless M.okPar do
    elasTetErrors "" M
    throw "the check failed"
  let H := M.shape
  unless H.coverOk do
    for (k, k') in HyperTet.Mesh.pairs (H.gridEntries H.gridStep) [] do
      unless H.sep k k' do
        throw s!"tetrahedra {k'} and {k} overlap (no plane separates them)"
      unless H.apart k k' do
        throw s!"tetrahedra {k'} and {k}: a face of one lies on a face of the other, but they do \
          not have the same three corners there (a hidden crack; make the two meshes match)"
    throw "the check failed"
  let e2 := M.eta2Par
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : M.okPar = true ∧ M.eta2Par ≤ tol ^ 2 ∧ M.shape.coverOk = true then
    return ⟨M, tol, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-! ### Quantities of interest -/

/-- The part of the quantity of interest that does not depend on the displacement:
`−Σ ∫ stressWeight · l`, since the stress is `C ε(u) − l`. -/
def elasTetShift (M : ElasTet.Mesh) (ws : Nat → Nat → HyperTet.Poly) : Rat :=
  -Par.sum (fun k => M.dotOn k 6 (ws k) (M.l k)) (List.range M.n)

/-- A checked quantity of interest. -/
structure VerifiedElasticTetGoal where
  /-- The checked certificate. -/
  V : VerifiedElasticTet
  /-- The weights on the displacement, per tetrahedron. -/
  wb : Nat → Nat → HyperTet.Poly
  /-- The weights on the strain, per tetrahedron (with `C` times the weights on the stress). -/
  wl : Nat → Nat → HyperTet.Poly
  /-- The weights on the stress, per tetrahedron. -/
  ws : Nat → Nat → HyperTet.Poly
  /-- The weights on the averages of the displacement over faces. -/
  wt : Nat → Nat → Nat → Rat
  /-- The dual solution. -/
  zh : Nat → Nat → HyperTet.Poly
  /-- The dual stress. -/
  ds : Nat → Nat → HyperTet.Poly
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
  okD : (V.M.withDual wb wl wt zh ds).okPar = true
  /-- **Proof**: the energy bound of the dual problem (rounded up, `eta2Par`). -/
  boundD : (V.M.withDual wb wl wt zh ds).eta2Par ≤ tolD ^ 2
  /-- **Proof**: the range holds the estimate (rounded down and rounded up) with room
  `tol · tolD` on both sides. -/
  range : lo ≤ V.M.goalDownPar (V.M.withDual wb wl wt zh ds) + elasTetShift V.M ws - V.tol * tolD ∧
    V.M.goalUpPar (V.M.withDual wb wl wt zh ds) + elasTetShift V.M ws + V.tol * tolD ≤ hi

/-- Validate the `goal` of a raw `elastic-tet-error` certificate; `none` when it has none. -/
def verifyElasticTetGoal (c : ElasticTetLit) (V : VerifiedElasticTet) :
    Except String (Option VerifiedElasticTetGoal) := do
  let some g := c.goal | return none
  let M := V.M
  let n := M.n
  checkTetRows "goal.volumeWeight" g.volumeWeight n 3
  checkTetRows "goal.strainWeight" g.strainWeight n 6
  checkTetRows "goal.stressWeight" g.stressWeight n 6
  let mut seen : Std.HashMap (Nat × Nat) (Array Rat) := {}
  for f in g.faceWeight.getD #[] do
    checkVector "goal.faceWeight.value" f.value 3
    checkTetFace "goal.faceWeight" n f.face
    let (k, i) := tetFaceOf f.face
    unless M.kind k i = 1 do throw s!"goal.faceWeight: face {f.face} is not on the surface"
    if seen.contains (k, i) then throw s!"goal.faceWeight: face {f.face} is listed twice"
    for a in [0:3] do
      if M.fix k i a && (f.value.getD a ⟨0, 1⟩).toRat != 0 then
        throw s!"goal.faceWeight: face {f.face}: the displacement along {axisLetter a} is fixed \
          there"
    seen := seen.insert (k, i) (f.value.map RatLit.toRat)
  unless g.z.size = c.nodes.size do
    throw s!"goal.z: need {c.nodes.size} rows (one per node), got {g.z.size}"
  checkRows "goal.z" g.z 3
  checkTetStress "goal.stress" g.stress n
  checkVector "goal: tol, lo, hi" #[g.tol, g.lo, g.hi] 3
  let WT := seen
  let WS := rows2 (g.stressWeight.getD #[])
  let WE := rows2 (g.strainWeight.getD #[])
  let WL := (Array.range n).map fun k => (Array.range 6).map fun v =>
    entry2 WE k v + (if WS.size = 0 then 0 else
      (List.finRange 6).foldl (fun acc j =>
        acc + (if h : v < 6 then M.C (M.mat k) ⟨v, h⟩ j else 0) * entry2 WS k j) 0)
  let wsA := constPolys WS
  let wlA := constPolys WL
  let wbA := constPolys (rows2 (g.volumeWeight.getD #[]))
  let zhA := elasTetDisp c.tetrahedra M.p g.z
  let dsA := elasTetStress M.p g.stress
  let wb := polyAt wbA
  let wl := polyAt wlA
  let ws := polyAt wsA
  let wt := fun k i a => (WT.getD (k, i) #[]).getD a 0
  let zh := polyAt zhA
  let ds := polyAt dsA
  let D := M.withDual wb wl wt zh ds
  unless D.okPar do
    elasTetErrors "goal: dual problem, " D
    throw "goal: the dual problem fails its checks"
  let tolD := g.tol.toRat
  unless decide (0 < tolD) do throw "goal.tol: must be above 0"
  unless decide (0 < V.tol) do throw "tol: must be above 0"
  let e2 := D.eta2Par
  unless decide (e2 ≤ tolD ^ 2) do
    throw s!"goal: the error of the dual problem may exceed goal.tol: the smallest that can be \
      proved is about {showDecUp (plateSqrtUp e2) 9}"
  let off := elasTetShift M ws
  let est := M.goalDownPar D + off
  let up := M.goalUpPar D + off
  let lo := g.lo.toRat
  let hi := g.hi.toRat
  let half := V.tol * tolD
  unless decide (lo ≤ est - half ∧ up + half ≤ hi) do
    throw s!"goal: the range may be too narrow: the estimate is {showDec est 9} and the proved \
      half-width is {showDecUp half 9}, so the smallest range is [{showDec (est - half) 9}, \
      {showDecUp (up + half) 9}]"
  if h : 0 < V.tol ∧ 0 < tolD ∧ (V.M.withDual wb wl wt zh ds).okPar = true ∧
      (V.M.withDual wb wl wt zh ds).eta2Par ≤ tolD ^ 2 ∧
      (lo ≤ V.M.goalDownPar (V.M.withDual wb wl wt zh ds) + elasTetShift V.M ws - V.tol * tolD ∧
        V.M.goalUpPar (V.M.withDual wb wl wt zh ds) + elasTetShift V.M ws + V.tol * tolD ≤ hi)
  then
    return some ⟨V, wb, wl, ws, wt, zh, ds, tolD, lo, hi, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2⟩
  else
    throw "goal: the check failed"

/-- `verifyElasticTet` of a certificate's JSON value. -/
def verifyElasticTetOfJson (j : Json) : Except String VerifiedElasticTet := do
  let c ← fromJson? (α := ElasticTetLit) j
  verifyElasticTet c

/-- Parse a JSON string and check it with its quantity of interest. -/
def verifyElasticTetJson (s : String) :
    Except String (VerifiedElasticTet × Option VerifiedElasticTetGoal) := do
  let c ← fromJson? (α := ElasticTetLit) (← Json.parse s)
  let V ← verifyElasticTet c
  return (V, ← verifyElasticTetGoal c V)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreElasticTetError

open Englib.Run Englib.Cert

/-- Checks `elastic-tet-error` certificates. -/
def checkElasticTet : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := ElasticTetLit) j)
  let V ← verifyElasticTet lit
  let G ← verifyElasticTetGoal lit V
  let goal := match G with
    | some G => s!"; for every true displacement, the quantity of interest lies in \
        [{showDec G.lo 9}, {showDecUp G.hi 9}]"
    | none => ""
  pure ("error-bounded",
    s!"  (the energy of the error of every true displacement, \
      Σ ∫ ε(u − u_h) · C ε(u − u_h), is at most {showDecUp V.tol 9}², \
      on {V.M.n} tetrahedra{goal}; ",
    ["3D elasticity with small displacements and linear materials (their stiffnesses, the loads \
        and the fixed faces) is the right model",
      "the solid made of the tetrahedra has the right shape (the checker proves that they do \
        not overlap and that no two surface faces lie on each other, but not that they match the \
        drawing of the part)",
      "the true displacement has strains of finite energy and solves the model in the weak sense; \
        its strains may grow without limit near edges and corners",
      "the bound is on the energy of the error, not on the stress at each point; a quantity of \
        interest (goal) is an integral or an average, never the largest stress; it says nothing \
        about the strength of the part",
      "with a goal: the dual problem has a solution of the same kind"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "elastic-tet-error", check := checkElasticTet }]

end Englib.Cert.Kinds.CoreElasticTetError

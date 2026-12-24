/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasBrick.Defs
public import Englib.Cert.Core.FiniteElement.BrickError
public import Englib.Cert.Core.Structure.Buckling
public import Std.Data.HashSet.Basic

/-!
# Certificates: the error of a 3D linear elasticity solution on bricks

```json
{ "kind": "elastic-brick-error",
  "x": [ ... ], "y": [ ... ], "z": [ ... ],
  "bricks": [[0, 0, 0], [1, 0, 0], ...],
  "C": [[c11, ..., c16], ..., [c16, ..., c66]],
  "u": [[ <ux>, <uy>, <uz> ], ...],
  "s": [[ <sxx>, <syy>, <szz>, <syz>, <sxz>, <sxy> ], ...],
  "faces": [{"brick": 0, "face": "xMin", "fix": "xyz"},
            {"brick": 7, "face": "zMax", "t": [[], [], <tz>]}, ...],
  "tol": 0.003 }
```

The model is 3D linear elasticity with small displacements: a solid made of bricks of the grid
`x`, `y`, `z` (`bricks` lists them by grid indices `[i, j, k]`, for the brick
`[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁] × [zₖ, zₖ₊₁]`), a linear material in each (`C`, stress `= C` strain
in Voigt's notation `(ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)`, `(σ_xx, σ_yy, σ_zz, σ_yz, σ_xz,
σ_xy)`), a load per unit of volume `b = [bx, by, bz]` (0 if left out) and, on the faces on the
boundary, fixed displacements or tractions. `C` is the same everywhere or given per brick in
`CCells`; `b` likewise in `bCells`. Polynomials in `x`, `y`, `z` are written as in
`brick-error`.

Every face on the boundary of the solid must be listed once in `faces`, as
`{"brick": n, "face": "xMin" | "xMax" | "yMin" | "yMax" | "zMin" | "zMax", …}` with `fix` (the
letters among `x`, `y`, `z` of the parts of the displacement that equal `g = [gx, gy, gz]`
there, 0 if left out) and, for the parts not fixed, the traction `t = [tx, ty, tz]` (force per
unit of area, polynomials, 0 if left out). A free face has neither.

`u[n]` is the finite element displacement in brick `n`, and `s[n]` a balanced stress built by
the producer.

The checker computes the compliance `S = C⁻¹` and its factors `S = L D Lᵀ` exactly and tests
that `S C = I` and every pivot is at least 0 (so `C` is positive definite), that the stress
balances the load in every brick, that the displacement and the traction of the stress are the
same seen from both bricks of every shared face, and that on the boundary each part of the
displacement is fixed or its traction is the load. Then it proves that for **every** true
displacement `u` (in the usual weak sense), the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `tol²` (`Englib.Core.FiniteElement.ElasBrick`).

## Main definitions

* `Cert.ElasticBrickLit`, `Cert.VerifiedElasticBrick`, `Cert.verifyElasticBrick`.

## Tags

certificate, JSON, finite elements, bricks, elasticity, error bound, a posteriori,
constitutive relation error, Prager–Synge
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A face on the boundary of the solid and what holds there (untrusted). -/
structure ElasticFaceLit where
  /-- The brick, an index into `bricks`. -/
  brick : Nat
  /-- The face: `"xMin"`, `"xMax"`, `"yMin"`, `"yMax"`, `"zMin"` or `"zMax"`. -/
  face : String
  /-- The fixed parts of the displacement: letters among `x`, `y`, `z`, or none. -/
  fix : Option String := none
  /-- The traction `[tx, ty, tz]` on the face (0 if left out). -/
  t : Option (Array Poly3Lit) := none
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure ElasticBrickLit where
  /-- Must be `"elastic-brick-error"`. -/
  kind : String
  /-- Grid planes along `x`, increasing. -/
  x : Array RatLit
  /-- Grid planes along `y`, increasing. -/
  y : Array RatLit
  /-- Grid planes along `z`, increasing. -/
  z : Array RatLit
  /-- The bricks of the solid, `[i, j, k]` on the grid. -/
  bricks : Array (Array Nat)
  /-- The stiffness, six rows of six (Voigt's notation), the same in every brick. -/
  C : Option (Array (Array RatLit)) := none
  /-- The stiffness per brick (replaces `C`). -/
  CCells : Option (Array (Array (Array RatLit))) := none
  /-- The load per unit of volume, `[bx, by, bz]` (0 if left out). -/
  b : Option (Array Poly3Lit) := none
  /-- The load per brick, `[[bx, by, bz], ...]` (replaces `b`). -/
  bCells : Option (Array (Array Poly3Lit)) := none
  /-- The displacement per brick, `[ux, uy, uz]`. -/
  u : Array (Array Poly3Lit)
  /-- The balanced stress per brick, `[sxx, syy, szz, syz, sxz, sxy]`. -/
  s : Array (Array Poly3Lit)
  /-- The displacement where fixed, `[gx, gy, gz]` (0 if left out). -/
  g : Option (Array Poly3Lit) := none
  /-- The faces on the boundary. -/
  faces : Array ElasticFaceLit
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  deriving FromJson, ToJson

/-- The names of the six faces of a brick, by index `f` (axis `f / 2`, high side if odd). -/
def brickFaceNames : List String := ["xMin", "xMax", "yMin", "yMax", "zMin", "zMax"]

/-- The index of a face name. -/
def brickFaceIdx (s : String) : Option Nat := brickFaceNames.idxOf? s

/-- A matrix of six rows of six fractions (0 where missing). -/
def mat6Of (A : Array (Array RatLit)) : Array (Array Rat) :=
  (Array.range 6).map fun i => (Array.range 6).map fun j => ((A.getD i #[]).getD j ⟨0, 1⟩).toRat

/-- The inverse of a square matrix of fractions, by Gauss–Jordan elimination with row swaps
(untrusted: the model checks `S C = I`); `none` if it is singular. -/
def invExact (n : Nat) (A : Array (Array Rat)) : Option (Array (Array Rat)) := Id.run do
  let mut M : Array (Array Rat) := (Array.range n).map fun i =>
    (Array.range n).map (fun j => (A.getD i #[]).getD j 0) ++
      (Array.range n).map fun j => if i = j then 1 else 0
  for c in [0:n] do
    let some p := (List.range' c (n - c)).find? (fun r => (M.getD r #[]).getD c 0 != 0)
      | return none
    let rp := M.getD p #[]
    M := (M.set! p (M.getD c #[])).set! c rp
    let piv := rp.getD c 1
    let rc := rp.map (· / piv)
    M := M.set! c rc
    for r in [0:n] do
      if r != c then
        let f := (M.getD r #[]).getD c 0
        if f != 0 then
          M := M.modify r fun row => (row.zip rc).map fun (a, b) => a - f * b
  return some (M.map fun row => row.extract n (2 * n))

/-- The material of a brick: stiffness, compliance and the factors of the compliance. -/
structure ElasMat where
  /-- Stiffness. -/
  C : Array (Array Rat)
  /-- Compliance (zero if the stiffness is singular). -/
  S : Array (Array Rat)
  /-- Factor `L` of the compliance. -/
  L : Array (Array Rat)
  /-- Pivots of the compliance. -/
  D : Array Rat

/-- Compute the compliance and its `LDLᵀ` factors (untrusted: checked by the model). -/
def elasMatOf (C : Array (Array Rat)) : ElasMat :=
  let S := (invExact 6 C).getD (Array.replicate 6 (Array.replicate 6 0))
  let (L, D) := ldlCompute 6 fun i j => (S.getD i #[]).getD j 0
  { C, S, L, D }

/-- Entry `(i, j)` of a table. -/
def tab6 (A : Array (Array Rat)) (i j : Fin 6) : Rat := (A.getD i #[]).getD j 0

/-- The data of a certificate, converted to fractions once. -/
structure ElasBrickData where
  /-- Number of bricks. -/
  n : Nat
  /-- Grid planes. -/
  xs : Array (Array Rat)
  /-- The grid indices of each brick. -/
  cell : Array (Nat × Nat × Nat)
  /-- The material of each brick. -/
  mat : Array ElasMat
  /-- The load per brick, `[bx, by, bz]`. -/
  b : Array (Array (List (List (List Rat))))
  /-- The displacement per brick. -/
  u : Array (Array (List (List (List Rat))))
  /-- The stress per brick. -/
  s : Array (Array (List (List (List Rat))))
  /-- The displacement where fixed. -/
  g : Array (List (List (List Rat)))
  /-- The brick of each grid cell of the solid. -/
  at_ : Std.HashMap (Nat × Nat × Nat) Nat
  /-- The faces on the boundary: fixed parts and traction. -/
  face : Std.HashMap (Nat × Nat) (String × Array (List (List (List Rat))))

/-- The grid cell next to `c` across face `f`, if it is inside the grid's indices. -/
def cellNext (c : Nat × Nat × Nat) (f : Nat) : Option (Nat × Nat × Nat) :=
  let (i, j, k) := c
  match f with
  | 0 => if i = 0 then none else some (i - 1, j, k)
  | 1 => some (i + 1, j, k)
  | 2 => if j = 0 then none else some (i, j - 1, k)
  | 3 => some (i, j + 1, k)
  | 4 => if k = 0 then none else some (i, j, k - 1)
  | _ => some (i, j, k + 1)

/-- Convert a certificate to fractions. -/
def elasBrickData (c : ElasticBrickLit) : ElasBrickData :=
  let n := c.bricks.size
  let m0 := elasMatOf (mat6Of (c.C.getD #[]))
  let pb (B : Array Poly3Lit) : Array (List (List (List Rat))) :=
    (Array.range 3).map fun r => poly3Of (B.getD r #[])
  let cells := c.bricks.map fun t => (t.getD 0 0, t.getD 1 0, t.getD 2 0)
  { n, xs := #[c.x.map RatLit.toRat, c.y.map RatLit.toRat, c.z.map RatLit.toRat],
    cell := cells,
    mat := match c.CCells with
      | some A => A.map fun m => elasMatOf (mat6Of m)
      | none => Array.replicate n m0,
    b := match c.bCells with
      | some A => A.map pb
      | none => Array.replicate n (pb (c.b.getD #[])),
    u := c.u.map pb, s := c.s.map fun S => (Array.range 6).map fun v => poly3Of (S.getD v #[]),
    g := pb (c.g.getD #[]),
    at_ := cells.zipIdx.foldl (init := {}) fun m (cl, k) => m.insert cl k,
    face := c.faces.foldl (init := {}) fun m e =>
      m.insert (e.brick, (brickFaceIdx e.face).getD 6) (e.fix.getD "", pb (e.t.getD #[])) }

/-- The neighbour of brick `k` across face `f`, if there is one in the solid. -/
def ElasBrickData.nbrOf (d : ElasBrickData) (k f : Nat) : Option Nat :=
  (cellNext (d.cell.getD k (0, 0, 0)) f).bind d.at_.get?

/-- The model of converted data: every value is looked up. A face that is neither shared nor
listed in `faces` gets kind 2, which the checks refuse. -/
def elasBrickMeshOfData (d : ElasBrickData) : ElasBrick.Mesh :=
  let cl (k : Nat) : Nat × Nat × Nat := d.cell.getD k (0, 0, 0)
  let idx (k a : Nat) : Nat := if a = 0 then (cl k).1 else if a = 1 then (cl k).2.1 else (cl k).2.2
  let fc (k f : Nat) := d.face.getD (k, f) ("", #[])
  let mt (k : Nat) := d.mat.getD k ⟨#[], #[], #[], #[]⟩
  { n := d.n,
    lo := fun k a => (d.xs.getD a #[]).getD (idx k a) 0,
    hi := fun k a => (d.xs.getD a #[]).getD (idx k a + 1) 0,
    C := fun k => tab6 (mt k).C, S := fun k => tab6 (mt k).S, L := fun k => tab6 (mt k).L,
    D := fun k i => (mt k).D.getD i 0,
    b := fun k r => (d.b.getD k #[]).getD r [], u := fun k r => (d.u.getD k #[]).getD r [],
    s := fun k v => (d.s.getD k #[]).getD v [], g := fun r => d.g.getD r [],
    nbr := fun k f => ((d.nbrOf k f).getD 0, if f % 2 = 1 then f - 1 else f + 1),
    kind := fun k f => if (d.nbrOf k f).isSome then 0 else if d.face.contains (k, f) then 1
      else 2,
    fix := fun k f r => ((fc k f).1.toList.contains (if r = 0 then 'x' else if r = 1 then 'y'
      else 'z')),
    t := fun k f r => ((fc k f).2.getD r []) }

/-- A checked certificate. -/
structure VerifiedElasticBrick where
  /-- The model. -/
  M : ElasBrick.Mesh
  /-- The bound on the energy norm of the error. -/
  tol : Rat
  /-- **Proof**: the checks of `ElasBrick.Mesh.ok`, run on several cores. -/
  ok : M.okPar = true
  /-- **Proof**: `η² ≤ tol²`, with `η²` rounded up (`eta2Par`). -/
  bound : M.eta2Par ≤ tol ^ 2

/-- Check each brick and face and say which one fails (for messages). -/
def elasBrickErrors (M : ElasBrick.Mesh) : Except String Unit := do
  for k in [0:M.n] do
    for a in [0:3] do
      unless decide (M.lo k a < M.hi k a) do
        throw s!"brick {k}: the grid planes must increase"
    unless M.matOk k do
      throw s!"C (brick {k}): the stiffness must be symmetric and positive definite (its \
        inverse is checked exactly, with an LDLᵀ factorisation)"
    for r in [0:3] do
      unless Poly3.isZero (M.bal k r) do
        throw s!"brick {k}: the stress does not balance the load along {"xyz".toList[r]!}"
    for f in [0:6] do
      unless M.faceOk k f do
        throw <| match M.kind k f with
          | 0 => s!"brick {k}, face {brickFaceNames[f]!}: the displacement differs on the two \
              sides of this shared face, or the traction of the stress across it differs"
          | 1 => s!"brick {k}, face {brickFaceNames[f]!}: on this face on the boundary, a \
              fixed part of the displacement differs from g, or the traction of the stress \
              differs from the load"
          | _ => s!"brick {k}, face {brickFaceNames[f]!}: no other brick shares this face, \
              and it is not listed in faces"

/-- Check a matrix of six rows of six fractions. -/
def checkMat6 (nm : String) (A : Array (Array RatLit)) : Except String Unit := do
  unless A.size = 6 do throw s!"{nm}: need 6 rows, got {A.size}"
  for r in A, i in [0:6] do checkVector s!"{nm}[{i}]" r 6
  for i in [0:6] do
    for j in [0:i] do
      unless ((A.getD i #[]).getD j ⟨0, 1⟩).toRat == ((A.getD j #[]).getD i ⟨0, 1⟩).toRat do
        throw s!"{nm}: the stiffness must be symmetric ({nm}[{i}][{j}] ≠ {nm}[{j}][{i}])"

/-- Check a list of `m` polynomials in `x`, `y`, `z`. -/
def checkPolys3 (nm : String) (A : Array Poly3Lit) (m : Nat) : Except String Unit := do
  unless A.size = m do throw s!"{nm}: need {m} polynomials, got {A.size}"
  for p in A, j in [0:m] do checkPoly3 s!"{nm}[{j}]" p

/-- Validate a raw `elastic-brick-error` certificate. -/
def verifyElasticBrick (c : ElasticBrickLit) : Except String VerifiedElasticBrick := do
  unless c.kind = "elastic-brick-error" do
    throw s!"kind: expected \"elastic-brick-error\", got \"{c.kind}\""
  checkVector "tol" #[c.tol] 1
  checkVector "x" c.x c.x.size
  checkVector "y" c.y c.y.size
  checkVector "z" c.z c.z.size
  let n := c.bricks.size
  if n = 0 then throw "bricks: need at least one brick"
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  for t in c.bricks, k in [0:n] do
    unless t.size = 3 do throw s!"bricks[{k}]: need [i, j, k], got {t}"
    unless t[0]! + 1 < c.x.size && t[1]! + 1 < c.y.size && t[2]! + 1 < c.z.size do
      throw s!"bricks[{k}]: {t} is not a brick of the grid"
    let cl := (t[0]!, t[1]!, t[2]!)
    if seen.contains cl then throw s!"bricks[{k}]: the brick {t} is listed twice"
    seen := seen.insert cl
  match c.C, c.CCells with
  | _, some A =>
    unless A.size = n do throw s!"CCells: need {n} matrices (one per brick), got {A.size}"
    for m in A, k in [0:n] do checkMat6 s!"CCells[{k}]" m
  | some m, none => checkMat6 "C" m
  | none, none => throw "C: the stiffness is missing (give C or CCells)"
  if let some B := c.b then checkPolys3 "b" B 3
  if let some A := c.bCells then
    unless A.size = n do throw s!"bCells: need {n} loads (one per brick), got {A.size}"
    for B in A, k in [0:n] do checkPolys3 s!"bCells[{k}]" B 3
  if let some G := c.g then checkPolys3 "g" G 3
  unless c.u.size = n do throw s!"u: need {n} displacements (one per brick), got {c.u.size}"
  for U in c.u, k in [0:n] do checkPolys3 s!"u[{k}]" U 3
  unless c.s.size = n do throw s!"s: need {n} stresses (one per brick), got {c.s.size}"
  for S in c.s, k in [0:n] do checkPolys3 s!"s[{k}]" S 6
  let D := elasBrickData c
  let mut seenF : Std.HashSet (Nat × Nat) := {}
  for e in c.faces, j in [0:c.faces.size] do
    unless e.brick < n do throw s!"faces[{j}].brick: no brick {e.brick}"
    let some f := brickFaceIdx e.face
      | throw s!"faces[{j}].face: unknown face \"{e.face}\" (use xMin, xMax, yMin, yMax, \
          zMin, zMax)"
    if seenF.contains (e.brick, f) then
      throw s!"faces[{j}]: face {e.face} of brick {e.brick} is listed twice"
    seenF := seenF.insert (e.brick, f)
    if (D.nbrOf e.brick f).isSome then
      throw s!"faces[{j}]: face {e.face} of brick {e.brick} is shared with another brick, not \
        on the boundary"
    if let some fx := e.fix then
      unless fx.toList.all ("xyz".toList.contains ·) do
        throw s!"faces[{j}].fix: expected letters among x, y, z, got \"{fx}\""
    if let some T := e.t then checkPolys3 s!"faces[{j}].t" T 3
  let M := elasBrickMeshOfData D
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  unless M.okPar do
    elasBrickErrors M
    throw "the check failed"
  let e2 := M.eta2Par
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : M.okPar = true ∧ M.eta2Par ≤ tol ^ 2 then
    return ⟨M, tol, h.1, h.2⟩
  else
    throw "the check failed"

/-- `verifyElasticBrick` of a certificate's JSON value. -/
def verifyElasticBrickOfJson (j : Json) : Except String VerifiedElasticBrick := do
  let c ← fromJson? (α := ElasticBrickLit) j
  verifyElasticBrick c

/-- Parse a JSON string and `verifyElasticBrick` it. -/
def verifyElasticBrickJson (s : String) : Except String VerifiedElasticBrick := do
  let j ← Json.parse s
  verifyElasticBrickOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreElasticBrickError

open Englib.Run Englib.Cert

/-- Checks `elastic-brick-error` certificates. -/
def checkElasticBrick : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := ElasticBrickLit) j)
  let V ← verifyElasticBrick lit
  pure ("error-bounded",
    s!"  (the energy of the error of every true displacement, \
      Σ ∫ ε(u − u_h) · C ε(u − u_h), is at most {showDecUp V.tol 9}², \
      on {V.M.n} bricks); ",
    ["3D elasticity with small displacements and a linear material (C, its loads and its \
        fixed faces) is the right model",
      "the solid made of the bricks has the right shape (bricks of one grid do not overlap, \
        but the checker does not prove that they match the drawing of the part)",
      "the true displacement is continuous on each brick, smooth inside it, has strains of \
        finite energy and solves the model in the weak sense; its strains may grow without \
        limit near edges and corners",
      "the bound is on the energy of the error, not on the stress or the displacement at \
        each point; it says nothing about the strength of the part"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "elastic-brick-error", check := checkElasticBrick }]

end Englib.Cert.Kinds.CoreElasticBrickError

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetLawGoal.Defs
public import Englib.Cert.Core.FiniteElement.TetError

/-!
# Certificates: finite elements with a conductivity that depends on the temperature

```json
{ "kind": "nonlinear-tet-error",
  "nodes": [[0, 0, 0], ...], "tetrahedra": [[0, 1, 2, 3], ...],
  "materials": [[[20, 54], [200, 47], [400, 40]], ...], "material": [0, 0, 1, ...],
  "f": 0, "u": [ <value at each node> ],
  "flow": [[ <flow out through each face> ], ...], "second": [[ <flow of the second field> ], ...],
  "kept": "7/10",
  "fixed": [{ "faces": [[0, 1], ...], "value": 20 }],
  "insulated": [[3, 2], ...], "tol": 12 }
```

The model is `−div (k(u) ∇u) + c u = f` in a solid made of tetrahedra: steady heat in materials
whose conductivity changes with the temperature `u`. A material is a list of points `[u, k]` with
growing `u`: straight lines in between, constant before the first point and after the last one.
`material` names the one of each tetrahedron. Everything else is as in `tet-error`: `c`, `cCells`,
`fCells`, `inflow`, `exchange`, and `flow`, which describes a balanced flux.

`second` describes a second balanced field `w` in the same way: what it carries out through each
face, 0 on faces with a given inflow. `kept` is the part of the smallest conductivity of each
material in which the error is measured; the rest pays for the change of the conductivity, and `w`
proves that it is enough.

The checker proves that for **every** solution `u` of the model (in the usual weak sense)
`Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²)`, plus half of the exchange coefficient times the average of
`(u − u_h)²` on each face that exchanges, is at most `tol²`, with `m = kept` times the smallest
conductivity of the material (`Englib.Core.FiniteElement.TetLaw`).

## Main definitions

* `Cert.NonlinearTetLit`, `Cert.VerifiedNonlinearTet`, `Cert.verifyNonlinearTetJson`.

## Main statements

* `Cert.VerifiedNonlinearTet.size_le`: **the error is at most `tol²`**.
* `Cert.VerifiedNonlinearTet.integral_union`: the tetrahedra do not overlap.
* `Cert.VerifiedNonlinearTetGoal.within`: **a quantity of interest lies in `[lo, hi]`** (optional
  `goal`).

## Tags

certificate, JSON, finite elements, tetrahedra, nonlinear, heat, conductivity, temperature
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A quantity of interest: `Σ ∫ weight · u`, plus each `faceWeight` times the average of `u` on
its face. With it, the solution of a second problem, whose load is the quantity. -/
structure NonlinearTetGoalLit where
  /-- The weight on `u`, per tetrahedron (0 if left out). -/
  weight : Option (Array RatLit) := none
  /-- The weights on averages over faces of the surface that are not fixed. -/
  faceWeight : Option (Array TetFaceLit) := none
  /-- The finite element solution of the second problem, one value per node. -/
  z : Array RatLit
  /-- The flows of its balanced flux, per tetrahedron. -/
  flow : Array (Array RatLit)
  /-- Per tetrahedron, about the slope of the curve times `∇u_h · ∇z_h` (any numbers close to it:
  the checker adds what the difference costs). -/
  turn : Array RatLit
  /-- Two numbers that share out the products of two errors: one for the smooth parts of the
  curves, one for their bends. -/
  share : Array RatLit
  /-- The claimed bound on the error of the second problem. -/
  tol : RatLit
  /-- Claimed lower end of the quantity. -/
  lo : RatLit
  /-- Claimed upper end of the quantity. -/
  hi : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure NonlinearTetLit where
  /-- Must be `"nonlinear-tet-error"`. -/
  kind : String
  /-- The corner points, `[x, y, z]`. -/
  nodes : Array (Array RatLit)
  /-- The tetrahedra: four indices into `nodes`. -/
  tetrahedra : Array (Array Nat)
  /-- The materials: points `[u, k]` with growing `u`. -/
  materials : Array (Array (Array RatLit))
  /-- The index of the material of each tetrahedron. -/
  material : Array Nat
  /-- The load. -/
  f : RatLit
  /-- The finite element solution, one value per node. -/
  u : Array RatLit
  /-- The flow of the balanced flux out through each of the four faces, per tetrahedron. -/
  flow : Array (Array RatLit)
  /-- The flow of the second field out through each of the four faces, per tetrahedron. -/
  second : Array (Array RatLit)
  /-- The part of the smallest conductivity in which the error is measured, between 0 and 1. -/
  kept : RatLit
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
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
  /-- The claimed bound on the error. -/
  tol : RatLit
  /-- A quantity of interest and its claimed range (optional). -/
  goal : Option NonlinearTetGoalLit := none
  deriving FromJson, ToJson

/-- The parts shared with `tet-error`, with the coefficient 1. -/
def NonlinearTetLit.plain (c : NonlinearTetLit) : TetErrorLit :=
  { kind := "tet-error", nodes := c.nodes, tetrahedra := c.tetrahedra, a := ⟨1, 1⟩, f := c.f,
    u := c.u, flow := c.flow, c := c.c, cCells := c.cCells, fCells := c.fCells, fixed := c.fixed,
    inflow := c.inflow, insulated := c.insulated, exchange := c.exchange, tol := c.tol }

/-- A material from its points. -/
def valueLawOf (A : Array (Array RatLit)) : ValueLaw :=
  let p := fun (q : Array RatLit) => ((q.getD 0 ⟨0, 1⟩).toRat, (q.getD 1 ⟨0, 1⟩).toRat)
  ⟨p (A.getD 0 #[]), ((A.toList.drop 1).map p)⟩

/-- The smallest coefficient of a material. -/
def leastOf (A : ValueLaw) : Rat := A.rest.foldl (fun m p => min m p.2) A.first.2

/-- The largest slope of a material, in size. -/
def steepestOf (A : ValueLaw) : Rat :=
  (A.rest.foldl (fun (m : Rat × (Rat × Rat)) p =>
    let s := Table.sl m.2 p
    (max m.1 (max s (-s)), p)) (0, A.first)).1

/-- The part of what is not kept that pays for the line in place of the curve, where the curve
bends. -/
def bendPart : Rat := 1 / 10

/-- What the checker works out for one tetrahedron. -/
structure LawCell where
  /-- The value of `u_h` at the origin. -/
  c0 : Rat
  /-- The slope of `u_h`. -/
  G : HyperTet.Pt
  /-- The line in place of the curve: its value at 0. -/
  al : Rat
  /-- Its slope. -/
  be : Rat
  /-- How far the curve is from it. -/
  dev : Rat
  /-- The parts of the smallest coefficient: kept, for the change, for the error, for the bends. -/
  parts : Rat × Rat × Rat × Rat
  /-- The weight of the square of the error that the second field covers. -/
  cov : Rat
  /-- What the bends add to the bound, per volume. -/
  extra : Rat
  /-- The second field at the origin. -/
  wa : HyperTet.Pt
  /-- A third of its divergence. -/
  wd : Rat

/-- Work out the line, the parts and the second field of a tetrahedron with corners `p`, values `v`
at the corners, and flows `w` of the second field. -/
def lawCellOf (A : ValueLaw) (low lip kept : Rat) (p : Nat → HyperTet.Pt) (v w : Nat → Rat) :
    LawCell :=
  let G := tetSlope p v
  let lo := min (min (v 0) (v 1)) (min (v 2) (v 3))
  let hi := max (max (v 0) (v 1)) (max (v 2) (v 3))
  let a := A.val lo
  let be := if lo < hi then (A.val hi - a) / (hi - lo) else 0
  let al := a - be * lo
  -- The farthest point of the curve from the line through its two ends.
  let dev := A.pts.foldl (fun m q =>
    if lo < q.1 ∧ q.1 < hi then
      let d := q.2 - (al + be * q.1)
      max m (max d (-d))
    else m) 0
  let rest := (1 - kept) * low
  let rho := if dev = 0 then 0 else bendPart * rest
  let mu := (rest - rho) / 2
  let G2 := G.1 * G.1 + G.2.1 * G.2.1 + G.2.2 * G.2.2
  let s := 2 / HyperTet.Mesh.Jq (p 0) (p 1) (p 2) (p 3)
  let at0 := fun (x : HyperTet.Pt → Rat) =>
    -s * (w 0 * x (p 0) + w 1 * x (p 1) + w 2 * x (p 2) + w 3 * x (p 3))
  let wa := (at0 (·.1), at0 (·.2.1), at0 (·.2.2))
  let wd := s * (w 0 + w 1 + w 2 + w 3)
  -- All that the second field pays for, if it is enough.
  let paid := (List.range 4).foldl (fun m i =>
    let x := wa.1 + wd * (p i).1
    let y := wa.2.1 + wd * (p i).2.1
    let z := wa.2.2 + wd * (p i).2.2
    min m (3 * wd - (x * x + y * y + z * z) / mu)) (3 * wd)
  let need := lip * lip * G2 / (4 * mu)
  { c0 := v 0 - HyperTet.Mesh.dotQ G (p 0), G := G, al := al, be := be, dev := dev,
    parts := (kept * low, mu, mu, rho), cov := max need (HyperTri.Mesh.downBits paid),
    extra := if dev = 0 then 0 else dev * dev * G2 / (4 * rho),
    wa := wa, wd := wd }

/-- The fields of `n` tetrahedra, each with its load on the slope added: the model's `s` holds both,
the flows of a certificate only the flux. As an array, so that they are computed once. -/
def withLoad (n : Nat) (s l : Nat → Fin 3 → HyperTet.Poly) :
    Array (HyperTet.Poly × HyperTet.Poly × HyperTet.Poly) :=
  (Array.range n).map fun k =>
    let f := fun j => Poly3.add (s k j) (l k j)
    (f 0, f 1, f 2)

/-- One of the three parts of a field. -/
def partOf (x : HyperTet.Poly × HyperTet.Poly × HyperTet.Poly) (j : Fin 3) : HyperTet.Poly :=
  if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2

/-- The model and the results described by a certificate. -/
def nonlinearTetOf (c : NonlinearTetLit) : HyperTet.LawMesh :=
  let M := tetMeshOf c.plain
  let n := M.n
  let A := c.materials.map valueLawOf
  let B := A.map fun a => (leastOf a, steepestOf a)
  let mat := fun k => c.material.getD k 0
  let law := fun k => A.getD (mat k) ⟨(0, 0), []⟩
  let lim := fun k => B.getD (mat k) (0, 0)
  let V := tetValues c.tetrahedra c.u
  let W := c.second.map fun r => r.map RatLit.toRat
  let w := fun k i => (W.getD k #[]).getD i 0
  let kept := c.kept.toRat
  let C := (Array.range n).map fun k =>
    lawCellOf (law k) (lim k).1 (lim k).2 kept (M.p k) (fun i => (V.getD k #[]).getD i 0) (w k)
  let none : LawCell := ⟨0, (0, 0, 0), 0, 0, 0, (0, 0, 0, 0), 0, 0, (0, 0, 0), 0⟩
  let cell := fun k => C.getD k none
  let co := fun (x : HyperTet.Pt) (j : Fin 3) => HyperTet.Mesh.coord j x
  let L : HyperTet.LawMesh :=
    { base := M, law := law, c0 := fun k => (cell k).c0, G := fun k => co (cell k).G,
      low := fun k => (lim k).1, lip := fun k => (lim k).2, al := fun k => (cell k).al,
      be := fun k => (cell k).be, dev := fun k => (cell k).dev, m := fun k => (cell k).parts.1,
      mu := fun k => (cell k).parts.2.1, nu := fun k => (cell k).parts.2.2.1,
      rho := fun k => (cell k).parts.2.2.2, cov := fun k => (cell k).cov,
      extra := fun k => (cell k).extra, wa := fun k => co (cell k).wa, wd := fun k => (cell k).wd,
      wf := w }
  let S := withLoad n M.s L.mesh.l
  { L with base := { M with s := fun k => partOf (S.getD k ([], [], [])) } }

/-- A checked certificate. -/
structure VerifiedNonlinearTet where
  /-- The mesh, the materials and the results. -/
  L : HyperTet.LawMesh
  /-- The bound. -/
  tol : Rat
  /-- **Proof**: the checks of the mesh, the balance, the materials and the second field. -/
  ok : L.ok = true
  /-- **Proof**: the bound is at most `tol²`. -/
  bound : L.bound ≤ tol ^ 2
  /-- **Proof**: no two tetrahedra overlap, and there is no hidden crack. -/
  cover : L.mesh.coverOk = true

/-- Say which tetrahedron fails the checks of the material or of the second field. -/
def lawCellErrors (L : HyperTet.LawMesh) : Except String Unit := do
  for k in [0:L.base.n] do
    unless L.lawOk k do
      unless (List.range 4).all (L.rimOk k) do
        throw s!"tetrahedron {k}: the second field carries more out through a face that exchanges \
          than a quarter of its exchange coefficient"
      unless (List.range 4).all (fun i => L.covers k (L.base.p k i)) do
        throw s!"tetrahedron {k}: the second field does not pay for the change of the conductivity \
          (its divergence is too small there; try a smaller kept, or a finer mesh)"
      throw s!"tetrahedron {k}: the check of its material failed"

/-- Validate a raw `nonlinear-tet-error` certificate. -/
def verifyNonlinearTet (c : NonlinearTetLit) : Except String VerifiedNonlinearTet := do
  unless c.kind = "nonlinear-tet-error" do
    throw s!"kind: expected \"nonlinear-tet-error\", got \"{c.kind}\""
  checkTetLit c.plain
  let n := c.tetrahedra.size
  for A in c.materials, j in [0:c.materials.size] do
    if A.isEmpty then throw s!"materials[{j}]: need at least one point [u, k]"
    checkRows s!"materials[{j}]" A 2
    let law := valueLawOf A
    unless isChainB (fun p q => decide (p.1 < q.1)) law.pts do
      throw s!"materials[{j}]: u must grow from point to point"
    unless decide (0 < leastOf law) do throw s!"materials[{j}]: k must be above 0"
  unless c.material.size = n do
    throw s!"material: need {n} numbers (one per tetrahedron), got {c.material.size}"
  for j in c.material do
    unless j < c.materials.size do throw s!"material: no material {j}"
  unless c.second.size = n do
    throw s!"second: need {n} rows (one per tetrahedron), got {c.second.size}"
  checkRows "second" c.second 4
  checkVector "kept" #[c.kept] 1
  let kept := c.kept.toRat
  unless decide (0 < kept ∧ kept < 1) do throw "kept: must lie between 0 and 1"
  let L := nonlinearTetOf c
  let M := L.mesh
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  unless L.ok do
    tetCellErrors "" M
    tetCellErrors "second field: " L.wmesh
    lawCellErrors L
    throw "the check failed"
  unless M.coverOk do
    tetCoverErrors M
    throw "the check failed"
  let e2 := L.bound
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : L.ok = true ∧ L.bound ≤ tol ^ 2 ∧ L.mesh.coverOk = true then
    return ⟨L, tol, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-! ### A quantity of interest -/

/-- What the checker works out about the curve of one tetrahedron for the quantity of interest: the
numbers `J`, `d`, `ex1` and `ex2` of `HyperTet.LawGoal`. -/
def bendsOf (L : HyperTet.LawMesh) (D : HyperTet.LawGoal) (k : Nat) : Rat × Rat × Rat × Rat :=
  let A := L.law k
  let be := L.be k
  let J := (A.rest.foldl (fun (m : Rat × (Rat × Rat)) p =>
    let s := Table.sl m.2 p - be
    (max m.1 (max s (-s)), p)) (max be (-be), A.first)).1
  let t := (List.range 4).map fun i => L.at_ k (L.base.p k i)
  let lo := t.foldl min (L.at_ k (L.base.p k 0))
  let hi := t.foldl max (L.at_ k (L.base.p k 0))
  -- The room up to the next bend on either side, if there is none inside.
  let near := fun (m : Option Rat) (x : Rat) => some (match m with
    | some y => min x y
    | none => x)
  let d := if L.dev k = 0 && decide (lo < hi) then
      ((A.pts.foldl (fun m p => if p.1 ≤ lo then near m (lo - p.1)
        else if hi ≤ p.1 then near m (p.1 - hi) else m) none).getD 0)
    else 0
  let q := L.absGG D k * J
  let o := L.off D k
  let c := 4 * D.theta2 * L.cov k
  let ex1 := if c = 0 then 0 else max (o * o / c) ((q + o) * (q + o) / c - q * d)
  let b := 4 * D.theta * L.m k
  let ex2 := if b = 0 then 0 else L.dev k * L.dev k * D.Gz2 k / b
  (J, d, ex1, ex2)

/-- The quantity of interest and the second problem described by a certificate. -/
def nonlinearGoalOf (c : NonlinearTetLit) (g : NonlinearTetGoalLit) (L : HyperTet.LawMesh) :
    HyperTet.LawGoal :=
  let n := L.base.n
  let w0 := tetCells n g.weight ⟨0, 1⟩
  let F : Std.HashMap (Nat × Nat) Rat :=
    (g.faceWeight.getD #[]).foldl (fun m f => m.insert (tetFaceOf f.face) f.value.toRat) {}
  let V := tetValues c.tetrahedra g.z
  let C := tetCells n c.cCells (c.c.getD ⟨0, 1⟩)
  let v := fun k i => (V.getD k #[]).getD i 0
  let W := g.flow.map fun r => r.map RatLit.toRat
  let w := fun k i => (W.getD k #[]).getD i 0
  let S := (Array.range n).map fun k =>
    let c := C.getD k 0
    tetField (L.base.p k) (fun i => c * v k i) (w k)
  let Z := (Array.range n).map fun k =>
    let s := tetSlope (L.base.p k) (v k)
    (v k 0 - HyperTet.Mesh.dotQ s (L.base.p k 0), s)
  let r := g.turn.map RatLit.toRat
  let kept := c.kept.toRat
  let D : HyperTet.LawGoal :=
    { w0 := fun k => w0.getD k 0, ws := fun k i => F.getD (k, i) 0,
      z0 := fun k => (Z.getD k (0, (0, 0, 0))).1,
      Gz := fun k j => HyperTet.Mesh.coord j (Z.getD k (0, (0, 0, 0))).2,
      s := fun k => partOf (S.getD k ([], [], [])),
      r := fun k => r.getD k 0, theta := (g.share.getD 0 ⟨0, 1⟩).toRat,
      theta2 := (g.share.getD 1 ⟨0, 1⟩).toRat,
      ratio := max (1 / 2) ((1 - kept) / (2 * kept)),
      J := fun _ => 0, d := fun _ => 0, ex1 := fun _ => 0, ex2 := fun _ => 0 }
  let S := withLoad n D.s (L.dual D).l
  let D := { D with s := fun k => partOf (S.getD k ([], [], [])) }
  let B := (Array.range n).map (bendsOf L D)
  let b := fun k => B.getD k (0, 0, 0, 0)
  { D with J := fun k => (b k).1, d := fun k => (b k).2.1, ex1 := fun k => (b k).2.2.1,
           ex2 := fun k => (b k).2.2.2 }

/-- A checked quantity of interest. -/
structure VerifiedNonlinearTetGoal where
  /-- The checked certificate. -/
  V : VerifiedNonlinearTet
  /-- The quantity and the second problem. -/
  D : HyperTet.LawGoal
  /-- The bound on the error of the second problem. -/
  tolD : Rat
  /-- Lower end. -/
  lo : Rat
  /-- Upper end. -/
  hi : Rat
  /-- **Proof**: both bounds are above 0. -/
  pos : 0 < V.tol ∧ 0 < tolD
  /-- **Proof**: the checks of the second problem. -/
  ok : V.L.goalOk D = true
  /-- **Proof**: its bound is at most `tolD²`. -/
  bound : V.L.goalEta D ≤ tolD ^ 2
  /-- **Proof**: the range holds the estimate with enough room on both sides. -/
  range : lo ≤ V.L.mesh.goalDownPar (V.L.weight D) - V.L.goalHalf D V.tol tolD ∧
    V.L.mesh.goalUpPar (V.L.weight D) + V.L.goalHalf D V.tol tolD ≤ hi

/-- Validate the `goal` of a raw `nonlinear-tet-error` certificate; `none` when it has none. -/
def verifyNonlinearTetGoal (c : NonlinearTetLit) (V : VerifiedNonlinearTet) :
    Except String (Option VerifiedNonlinearTetGoal) := do
  let some g := c.goal | return none
  let n := c.tetrahedra.size
  if let some A := g.weight then checkVector "goal.weight" A n
  let F := tetFaces c.plain
  for f in g.faceWeight.getD #[] do
    checkVector "goal.faceWeight.value" #[f.value] 1
    checkTetFace "goal.faceWeight" n f.face
    let x := tetFaceOf f.face
    unless F.inflow.contains x || F.exchange.contains x do
      throw s!"goal.faceWeight: face {f.face} is not listed in inflow, insulated or exchange"
  checkVector "goal.z" g.z c.nodes.size
  unless g.flow.size = n do
    throw s!"goal.flow: need {n} rows (one per tetrahedron), got {g.flow.size}"
  checkRows "goal.flow" g.flow 4
  checkVector "goal.turn" g.turn n
  checkVector "goal.share" g.share 2
  checkVector "goal: tol, lo, hi" #[g.tol, g.lo, g.hi] 3
  let L := V.L
  let D := nonlinearGoalOf c g L
  let tolD := g.tol.toRat
  let lo := g.lo.toRat
  let hi := g.hi.toRat
  unless decide (0 < V.tol ∧ 0 < tolD) do throw "goal.tol: must be above 0"
  unless L.goalOk D do
    tetCellErrors "goal: second problem, " (L.dual D)
    throw "goal: share or turn does not fit (the numbers in share must be large enough, those in \
      turn close to what they stand for)"
  let e2 := L.goalEta D
  unless decide (e2 ≤ tolD ^ 2) do
    throw s!"goal: the error of the second problem may exceed goal.tol: the smallest that can be \
      proved is about {showDecUp (plateSqrtUp e2) 9}"
  let half := L.goalHalf D V.tol tolD
  let est := L.mesh.goalDownPar (L.weight D)
  let up := L.mesh.goalUpPar (L.weight D)
  unless decide (lo ≤ est - half ∧ up + half ≤ hi) do
    throw s!"goal: the range may be too narrow: the estimate is {showDec est 9} and the proved \
      range is this plus or minus about {showDecUp half 9}"
  if h : (0 < V.tol ∧ 0 < tolD) ∧ L.goalOk D = true ∧ L.goalEta D ≤ tolD ^ 2 ∧
      lo ≤ L.mesh.goalDownPar (L.weight D) - L.goalHalf D V.tol tolD ∧
        L.mesh.goalUpPar (L.weight D) + L.goalHalf D V.tol tolD ≤ hi then
    return some ⟨V, D, tolD, lo, hi, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    throw "goal: the check failed"

/-- `verifyNonlinearTet` of a certificate's JSON value. -/
def verifyNonlinearTetOfJson (j : Json) : Except String VerifiedNonlinearTet := do
  let c ← fromJson? (α := NonlinearTetLit) j
  verifyNonlinearTet c

/-- Parse a JSON string and `verifyNonlinearTet` it. -/
def verifyNonlinearTetJson (s : String) : Except String VerifiedNonlinearTet := do
  let j ← Json.parse s
  verifyNonlinearTetOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNonlinearTetError

open Englib.Run Englib.Cert

/-- Checks `nonlinear-tet-error` certificates. -/
def checkNonlinearTet : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := NonlinearTetLit) j)
  let V ← verifyNonlinearTet lit
  let G ← verifyNonlinearTetGoal lit V
  let goal := match G with
    | some G => s!"; the quantity of interest lies in [{showDec G.lo 9}, {showDec G.hi 9}]"
    | none => ""
  let exch := if (lit.exchange.getD #[]).isEmpty then "" else
    " plus half of the exchange coefficient times the average of (u − u_h)² on each face that \
      exchanges"
  pure ("error-bounded",
    s!"  (the error of every solution, Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²){exch}, is at most \
      {showDecUp V.tol 9}², on {V.L.base.n} tetrahedra, with m = {showDec lit.kept.toRat 6} times \
      the smallest conductivity of the material{goal}; ",
    ["the equation -div (k(u) ∇u) + c u = f, its load, its fixed values, its inflows and its \
        exchange with the surroundings are the right model",
      "the curve of each material is right, also outside its points, where it is constant",
      "the solid made of the tetrahedra has the right shape (the checker proves that they do \
        not overlap and that no two surface faces lie on each other, but not that they match the \
        drawing of the part)",
      "the true solution has a slope of finite energy and solves the model in the weak sense",
      "the bound is on the energy of the error, not on the error at each point; the quantity of \
        interest (goal) is an integral or an average, never the value at one point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "nonlinear-tet-error", check := checkNonlinearTet }]

end Englib.Cert.Kinds.CoreNonlinearTetError

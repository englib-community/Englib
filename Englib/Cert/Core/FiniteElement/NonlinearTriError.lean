/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriLaw.Defs
public import Englib.Cert.Core.FiniteElement.TriError

/-!
# Certificates: the error of finite elements with a saturating material on triangles

```json
{ "kind": "nonlinear-tri-error",
  "nodes": [[0, 0], ...],
  "triangles": [[0, 1, 2], ...],
  "materials": [{ "start": 200, "knots": [["1/4", 120], [1, 110], ...] }, ...],
  "material": [0, 1, 1, ...],
  "f": 0, "fCells": [1000000, 0, ...],
  "u": [ <value at each node> ], "flow": [[ <flow out through each side> ], ...],
  "fixed": [[0, 0], ...], "insulated": [[3, 2], ...],
  "tol": 0.9, "energy": { "lo": -2.9, "hi": -2.3 } }
```

The model is `−div (ν(|∇u|²) ∇u − F) = f` on a region made of triangles: the magnetic field in the
cross-section of a long machine (`u` the vector potential, `|∇u|` the flux density, `ν` the
reluctivity, `f` the current density, `F` the magnets), or another flux that is not proportional to
the slope. A material gives `ν` as a function of `s = |∇u|²`: `start` at `s = 0`, then the points
`knots`; linear between two points, constant after the last one. `material` names the one of each
triangle.

`f` is the same everywhere, or is given per triangle in `fCells`; `F` is given per triangle in
`loads`, as `[Fx, Fy]` (0 if left out). `nodes`, `triangles`, `fixed`, `insulated` and `g` are as in
`tri-error`. `u` holds the finite element solution (linear elements), one value per node, and
`flow`, per triangle, how much of a balanced flux goes out through each side: side `i` goes from
corner `i` to the next.

On each triangle the checker finds itself a number `m`: seen from the computed slope, the flux of
the material changes at least `m` times as fast as the slope, whatever the true slope is. Then it
proves that for **every** solution `u` of the model (in the usual weak sense),
`Σ ∫ m |∇u − ∇u_h|² ≤ tol²`, and that the total energy
`Σ ∫ (W(|∇u|²) − F · ∇u − f u)` lies in `energy`, with `W(s) = ½ ∫₀ˢ ν`
(`Englib.Core.FiniteElement.TriLaw`).

## Main definitions

* `Cert.NonlinearTriLit`, `Cert.VerifiedNonlinearTri`, `Cert.verifyNonlinearTriJson`.

## Main statements

* `Cert.VerifiedNonlinearTri.error_le`: **the error is at most `tol²`**.
* `Cert.VerifiedNonlinearTri.energy_within`: **the total energy lies in `[lo, hi]`**.
* `Cert.VerifiedNonlinearTri.integral_union`: the triangles do not overlap.

## Tags

certificate, JSON, finite elements, nonlinear, magnetic field, saturation, steel, error bound
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A material (untrusted): its coefficient at slope 0, and points `[s, ν]` with `s = |∇u|²`. -/
structure SecantLawLit where
  /-- The coefficient at slope 0. -/
  start : RatLit
  /-- The points `[s, ν]`, with growing `s`. -/
  knots : Array (Array RatLit)
  deriving FromJson, ToJson

/-- The claimed range of the total energy (untrusted). -/
structure EnergyRangeLit where
  /-- Lower end. -/
  lo : RatLit
  /-- Upper end. -/
  hi : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure NonlinearTriLit where
  /-- Must be `"nonlinear-tri-error"`. -/
  kind : String
  /-- The corner points, `[x, y]`. -/
  nodes : Array (Array RatLit)
  /-- The triangles: three indices into `nodes`, counterclockwise. -/
  triangles : Array (Array Nat)
  /-- The materials. -/
  materials : Array SecantLawLit
  /-- The index of the material of each triangle. -/
  material : Array Nat
  /-- The load `f`. -/
  f : RatLit
  /-- The load `f` per triangle (instead of `f`). -/
  fCells : Option (Array RatLit) := none
  /-- The load `F` on the slope per triangle, `[Fx, Fy]` (0 if left out). -/
  loads : Option (Array (Array RatLit)) := none
  /-- The finite element solution, one value per node. -/
  u : Array RatLit
  /-- The flows of a balanced flux out through the three sides of each triangle. -/
  flow : Array (Array RatLit)
  /-- The value on the fixed sides, a polynomial (0 if left out). -/
  g : Option Poly2Lit := none
  /-- The sides with a fixed value, as `[triangle, side]`. -/
  fixed : Array (Array Nat)
  /-- The sides that nothing crosses, as `[triangle, side]`. -/
  insulated : Option (Array (Array Nat)) := none
  /-- The claimed bound: `Σ ∫ m |∇u − ∇u_h|² ≤ tol²`. -/
  tol : RatLit
  /-- The claimed range of the total energy (optional). -/
  energy : Option EnergyRangeLit := none
  deriving FromJson, ToJson

/-- A material, converted to fractions. -/
def SecantLawLit.law (c : SecantLawLit) : SecantLaw :=
  ⟨c.start.toRat, (c.knots.map fun p =>
    ((p.getD 0 ⟨0, 1⟩).toRat, (p.getD 1 ⟨0, 1⟩).toRat)).toList⟩

/-- The linear function with the values `v` at the corners `p` of a triangle: its value at the
origin and its slopes. -/
def triInterp (p : Nat → Rat × Rat) (v : Nat → Rat) : Rat × Rat × Rat :=
  let J := HyperTri.Mesh.Jq (p 0) (p 1) (p 2)
  let a := v 1 - v 0
  let b := v 2 - v 0
  let qx := (a * ((p 2).2 - (p 0).2) - b * ((p 1).2 - (p 0).2)) / J
  let qy := (b * ((p 1).1 - (p 0).1) - a * ((p 2).1 - (p 0).1)) / J
  (v 0 - qx * (p 0).1 - qy * (p 0).2, qx, qy)

/-- The simplest field on a triangle with the flows `w` out through its sides (Raviart–Thomas):
`Σ w i ((x, y) − the corner opposite side i) / J`. -/
def triField (p : Nat → Rat × Rat) (w : Nat → Rat) : List (List Rat) × List (List Rat) :=
  let J := HyperTri.Mesh.Jq (p 0) (p 1) (p 2)
  let s := (w 0 + w 1 + w 2) / J
  let cx := (w 0 * (p 2).1 + w 1 * (p 0).1 + w 2 * (p 1).1) / J
  let cy := (w 0 * (p 2).2 + w 1 * (p 0).2 + w 2 * (p 1).2) / J
  ([[-cx], [s]], [[-cy, s]])

/-- The model and the results described by a certificate. -/
def nonlinearTriOf (c : NonlinearTriLit) : HyperTri.LawMesh :=
  let n := c.triangles.size
  let pts : Array (Rat × Rat) :=
    c.nodes.map fun q => ((q.getD 0 ⟨0, 1⟩).toRat, (q.getD 1 ⟨0, 1⟩).toRat)
  let cor := c.triangles.map fun t => t.map fun j => pts.getD j (0, 0)
  let p := fun k i => (cor.getD k #[]).getD i (0, 0)
  let U := c.u.map RatLit.toRat
  let V := c.triangles.map fun t => t.map fun j => U.getD j 0
  let Q := (Array.range n).map fun k => triInterp (p k) fun i => (V.getD k #[]).getD i 0
  let W := c.flow.map fun r => r.map RatLit.toRat
  let R := (Array.range n).map fun k => triField (p k) fun i => (W.getD k #[]).getD i 0
  let A := c.materials.map SecantLawLit.law
  let law := fun k => A.getD (c.material.getD k 0) ⟨0, []⟩
  let G := (Array.range n).map fun k =>
    let q := Q.getD k (0, 0, 0)
    (law k).best (q.2.1 * q.2.1 + q.2.2 * q.2.2)
  let F := match c.fCells with
    | some F => F.map RatLit.toRat
    | none => Array.replicate n c.f.toRat
  let L := (c.loads.getD #[]).map fun r => r.map RatLit.toRat
  let nb := sidesShared c.triangles
  let mark (A : Array (Array Nat)) : Std.HashMap (Nat × Nat) Unit :=
    A.foldl (fun m s => m.insert (s.getD 0 0, s.getD 1 0) ()) {}
  let fix := mark c.fixed
  let ins := mark (c.insulated.getD #[])
  let K := (Array.range n).map fun k => (Array.range 3).map fun i =>
    if nb.contains (k, i) then 0 else if ins.contains (k, i) then 1
    else if fix.contains (k, i) then 2 else 3
  { n := n, p := p, law := law, m := fun k => G.getD k 0, f := fun k => F.getD k 0,
    c0 := fun k => (Q.getD k (0, 0, 0)).1, qx := fun k => (Q.getD k (0, 0, 0)).2.1,
    qy := fun k => (Q.getD k (0, 0, 0)).2.2, Fx := fun k => (L.getD k #[]).getD 0 0,
    Fy := fun k => (L.getD k #[]).getD 1 0, rx := fun k => (R.getD k ([], [])).1,
    ry := fun k => (R.getD k ([], [])).2, g := poly2Of (c.g.getD #[]),
    nbr := fun k i => nb.getD (k, i) (0, 0), kind := fun k i => (K.getD k #[]).getD i 3 }

/-- A checked certificate. -/
structure VerifiedNonlinearTri where
  /-- The mesh, the materials and the results. -/
  L : HyperTri.LawMesh
  /-- The bound. -/
  tol : Rat
  /-- **Proof**: the checks of the mesh, the balance and the materials. -/
  ok : L.ok = true
  /-- **Proof**: `η² ≤ tol²`, with `η²` rounded up. -/
  bound : L.mesh.eta2Par ≤ tol ^ 2
  /-- **Proof**: no two triangles overlap. -/
  sep : L.mesh.sepFastQ = true
  /-- **Proof**: no corner lies inside a side on the edge. -/
  hang : L.mesh.hangFast = true

/-- A checked range of the total energy. -/
structure VerifiedEnergyRange (V : VerifiedNonlinearTri) where
  /-- Lower end. -/
  lo : Rat
  /-- Upper end. -/
  hi : Rat
  /-- **Proof**: the range holds the energy of the computed solution, with room `tol² / 2` below. -/
  range : lo ≤ V.L.potDown - V.tol ^ 2 / 2 ∧ V.L.potUp ≤ hi

/-- Say what is wrong with a material, if anything. -/
def checkSecantLaw (nm : String) (A : SecantLaw) : Except String Unit := do
  let mut last : Rat := 0
  for p in A.knots do
    unless last < p.1 do throw s!"{nm}.knots: s must be above 0 and grow"
    last := p.1
  unless A.rises 0 do
    throw s!"{nm}: the flux falls for a growing slope, or the coefficient is below 0 (between two \
      points the coefficient is linear in s = |∇u|²: add points where the curve bends)"

/-- Validate a raw `nonlinear-tri-error` certificate. -/
def verifyNonlinearTri (c : NonlinearTriLit) : Except String VerifiedNonlinearTri := do
  unless c.kind = "nonlinear-tri-error" do
    throw s!"kind: expected \"nonlinear-tri-error\", got \"{c.kind}\""
  checkVector "f" #[c.f] 1
  checkVector "tol" #[c.tol] 1
  checkPoly2 "g" (c.g.getD #[])
  for p in c.nodes, j in [0:c.nodes.size] do checkVector s!"nodes[{j}]" p 2
  let n := c.triangles.size
  if n = 0 then throw "triangles: need at least one triangle"
  for t in c.triangles, k in [0:n] do
    unless t.size = 3 do throw s!"triangles[{k}]: need 3 corners, got {t.size}"
    for j in t do
      unless j < c.nodes.size do throw s!"triangles[{k}]: no node {j}"
  for A in c.materials, j in [0:c.materials.size] do
    checkVector s!"materials[{j}].start" #[A.start] 1
    for p in A.knots, i in [0:A.knots.size] do checkVector s!"materials[{j}].knots[{i}]" p 2
    checkSecantLaw s!"materials[{j}]" A.law
  unless c.material.size = n do
    throw s!"material: need {n} numbers (one per triangle), got {c.material.size}"
  for j in c.material do
    unless j < c.materials.size do throw s!"material: no material {j}"
  if let some A := c.fCells then checkVector "fCells" A n
  for (nm, A, size) in [("flow", c.flow, 3), ("loads", c.loads.getD (Array.replicate n
      #[⟨0, 1⟩, ⟨0, 1⟩]), 2)] do
    unless A.size = n do throw s!"{nm}: need {n} rows (one per triangle), got {A.size}"
    for r in A, k in [0:n] do checkVector s!"{nm}[{k}]" r size
  checkVector "u" c.u c.nodes.size
  for (nm, A) in [("fixed", c.fixed), ("insulated", c.insulated.getD #[])] do
    for s in A do
      unless s.size = 2 && s.getD 0 n < n && s.getD 1 3 < 3 do
        throw s!"{nm}: {s} is not a side [triangle, side] with side 0, 1 or 2"
  let L := nonlinearTriOf c
  let M := L.mesh
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  unless L.ok do
    triCellErrors "" M
    for k in [0:n] do
      unless L.lawOk k do throw s!"triangle {k}: the check of its material failed"
    throw "the check failed"
  unless M.sepFastQ do
    if let some (a, b) := overlapPair M (M.gridEntries M.gridStepQ) then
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
  if h : L.ok = true ∧ L.mesh.eta2Par ≤ tol ^ 2 ∧ L.mesh.sepFastQ = true ∧
      L.mesh.hangFast = true then
    return ⟨L, tol, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    throw "the check failed"

/-- Validate the `energy` of a certificate; `none` when it has none. -/
def verifyEnergyRange (c : NonlinearTriLit) (V : VerifiedNonlinearTri) :
    Except String (Option (VerifiedEnergyRange V)) := do
  let some e := c.energy | return none
  checkVector "energy: lo, hi" #[e.lo, e.hi] 2
  let lo := e.lo.toRat
  let hi := e.hi.toRat
  if h : lo ≤ V.L.potDown - V.tol ^ 2 / 2 ∧ V.L.potUp ≤ hi then
    return some ⟨lo, hi, h⟩
  else
    throw s!"energy: the range may be too narrow: the smallest that can be proved is about \
      [{showDec (V.L.potDown - V.tol ^ 2 / 2) 9}, {showDecUp V.L.potUp 9}]"

/-- `verifyNonlinearTri` of a certificate's JSON value. -/
def verifyNonlinearTriOfJson (j : Json) : Except String VerifiedNonlinearTri := do
  let c ← fromJson? (α := NonlinearTriLit) j
  verifyNonlinearTri c

/-- Parse a JSON string and `verifyNonlinearTri` it. -/
def verifyNonlinearTriJson (s : String) : Except String VerifiedNonlinearTri := do
  let j ← Json.parse s
  verifyNonlinearTriOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNonlinearTriError

open Englib.Run Englib.Cert

/-- Checks `nonlinear-tri-error` certificates. -/
def checkNonlinearTri : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := NonlinearTriLit) j)
  let V ← verifyNonlinearTri lit
  let E ← verifyEnergyRange lit V
  let energy := match E with
    | some E => s!"; the total energy of every solution, Σ ∫ (W(|∇u|²) − F · ∇u − f u), lies in \
        [{showDec E.lo 9}, {showDecUp E.hi 9}]"
    | none => ""
  pure ("error-bounded",
    s!"  (the error of every solution, Σ ∫ m |∇u − ∇u_h|², is at most {showDecUp V.tol 9}², on \
      {V.L.n} triangles, with m the least growth of the flux of the material seen from the \
      computed slope{energy}; ",
    ["the equation -div (ν(|∇u|²) ∇u − F) = f, its loads and its side conditions are the right \
        model: a plane problem, the same material behaviour in every direction, and for a \
        magnetic field no hysteresis and no eddy currents",
      "the curve of each material is right, also after its last point, where ν is constant",
      "the region made of the triangles has the right shape (the checker proves that they do \
        not overlap, but not that they match the drawing of the part)",
      "the true solution has a slope of finite energy and solves the model in the weak sense",
      "the bound is on the energy of the error, not on the error at each point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "nonlinear-tri-error", check := checkNonlinearTri }]

end Englib.Cert.Kinds.CoreNonlinearTriError

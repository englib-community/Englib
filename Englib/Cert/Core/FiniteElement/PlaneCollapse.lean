/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriCollapse.Defs
public import Englib.Core.FiniteElement.TriCover.Defs
public import Englib.Cert.Core.FiniteElement.TriError

/-!
# Certificates: collapse loads of plane bodies on triangle meshes

The model: a body in plane strain, cut into triangles, of a rigid, perfectly plastic material with
the Mohr–Coulomb strength (`strength` `c`, `friction` `sin φ`; without friction, Tresca with shear
strength `c`, or von Mises with `c = σ_y / √3`) and the associated flow rule, under forces on its
sides and per area (`Englib.Core.FiniteElement.TriCollapse`). Loads marked `live` are multiplied by
a load factor; loads marked `dead` are always there. The claim is about the **collapse load
factor**:

* `lower`: a stress per triangle, linear, in exact balance with the loads at a factor, nowhere
  above the strength. The body carries that factor.
* `upper`: a velocity per triangle, linear, which may jump along the sides, following the flow rule
  (without friction no change of volume). Its plastic work is less than the work the loads would
  put in above a factor, so no stress field exists there.

A certificate has either of the two, or both. A solver (linear or cone programming) finds the
fields; the checker verifies them with fractions and a comparison of squares. It also checks that
no two triangles overlap and that no corner lies inside a side on the edge.

Simplifications: plane strain, perfect plasticity with an associated flow rule, small
displacements, no buckling or fracture. The mesh must be the shape of the body, which is not
checked. This says nothing about the safety of a real structure.

## Main definitions

* `Cert.PlaneCollapseLit`, `Cert.VerifiedPlaneCollapse`, `Cert.verifyPlaneCollapseJson`.

## Main statements

In `Englib.Cert.Core.FiniteElement.PlaneCollapse.Meaning`:

* `Cert.VerifiedPlaneCollapse.carries`: **a stress field exists at the lower factor**.
* `Cert.VerifiedPlaneCollapse.collapses`: **no stress field exists above the upper factor**.

## Tags

certificate, JSON, limit analysis, collapse load, plasticity, finite elements, footing, slope

## Summary

- Contents: collapse loads of plane bodies (finite element limit analysis)
- Results: **a checked stress field and mechanism bracket the collapse load factor**

## Field

401102 (Environmentally sustainable engineering: geotechnics).
-/

@[expose] public section

open Englib.Run Englib.TriCollapse

namespace Englib.Cert

/-- The forces on one side of a triangle (untrusted). -/
structure PlaneLoadLit where
  /-- The side, as `[triangle, side]`. -/
  side : Array Nat
  /-- The force `[Fx, Fy]` on the side that the load factor multiplies (0 if left out). -/
  live : Option (Array RatLit) := none
  /-- The force `[Fx, Fy]` on the side that is always there (0 if left out). -/
  dead : Option (Array RatLit) := none
  deriving FromJson, ToJson

/-- A stress field and the load factor it is claimed to carry (untrusted). -/
structure PlaneLowerLit where
  /-- The load factor. -/
  factor : RatLit
  /-- For each triangle, at each of its three corners, `[σxx, σyy, σxy]`. -/
  stress : Array (Array (Array RatLit))
  deriving FromJson, ToJson

/-- A velocity field and the load factor it is claimed to rule out (untrusted). -/
structure PlaneUpperLit where
  /-- The load factor. -/
  factor : RatLit
  /-- For each triangle, at each of its three corners, `[vx, vy]`. -/
  velocity : Array (Array (Array RatLit))
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure PlaneCollapseLit where
  /-- Must be `"plane-collapse"`. -/
  kind : String
  /-- The corner points, `[x, y]`, all different. -/
  nodes : Array (Array RatLit)
  /-- The triangles: three indices into `nodes`, counterclockwise. -/
  triangles : Array (Array Nat)
  /-- Strength `c` of the material: the shear strength, or with friction the cohesion times
  `cos φ`. -/
  strength : RatLit
  /-- Strength per triangle (replaces `strength`). -/
  strengthCells : Option (Array RatLit) := none
  /-- The sine of the friction angle `φ` (0 if left out). -/
  friction : Option RatLit := none
  /-- The sine of the friction angle per triangle (replaces `friction`). -/
  frictionCells : Option (Array RatLit) := none
  /-- The fixed sides, as `[triangle, side]`: no movement through them, and slip against the
  support costs work. -/
  fixed : Option (Array (Array Nat)) := none
  /-- The roller sides: no movement through them, free movement along them. -/
  rollers : Option (Array (Array Nat)) := none
  /-- The forces on sides. A side on the edge that is not fixed, a roller or listed here is
  free. -/
  loads : Option (Array PlaneLoadLit) := none
  /-- The force per area `[bx, by]` that the load factor multiplies (0 if left out). -/
  body : Option (Array RatLit) := none
  /-- The force per area `[wx, wy]` that is always there, such as the weight (0 if left out). -/
  weight : Option (Array RatLit) := none
  /-- A stress field at a load factor (optional). -/
  lower : Option PlaneLowerLit := none
  /-- A velocity field above which nothing is carried (optional). -/
  upper : Option PlaneUpperLit := none
  deriving FromJson, ToJson

/-- The data of a certificate, converted to fractions once. -/
structure PlaneData where
  /-- Number of triangles. -/
  n : Nat
  /-- The corners of each triangle. -/
  cor : Array (Array (Rat × Rat))
  /-- The strength per triangle. -/
  c : Array Rat
  /-- The sine of the friction angle per triangle. -/
  s : Array Rat
  /-- The live force per side, `3 k + i`. -/
  live : Array (Rat × Rat)
  /-- The dead force per side, `3 k + i`. -/
  dead : Array (Rat × Rat)
  /-- The live force per area. -/
  body : Rat × Rat
  /-- The dead force per area. -/
  weight : Rat × Rat
  /-- The other side of each shared side. -/
  nbr : Std.HashMap (Nat × Nat) (Nat × Nat)
  /-- The kind of each side. -/
  kinds : Array (Array Nat)

/-- Two fractions from JSON (0 if left out). -/
def planePair (a : Option (Array RatLit)) : Rat × Rat :=
  match a with
  | some a => ((a.getD 0 ⟨0, 1⟩).toRat, (a.getD 1 ⟨0, 1⟩).toRat)
  | none => (0, 0)

/-- Convert a certificate to fractions. -/
def planeData (c : PlaneCollapseLit) : PlaneData :=
  let nb := sidesShared c.triangles
  let fix := c.fixed.getD #[]
  let rol := c.rollers.getD #[]
  let n := c.triangles.size
  let pts : Array (Rat × Rat) := c.nodes.map fun q => planePair (some q)
  let forces := fun (f : PlaneLoadLit → Option (Array RatLit)) =>
    (c.loads.getD #[]).foldl (init := Array.replicate (3 * n) ((0 : Rat), (0 : Rat)))
      fun A l => A.setIfInBounds (3 * l.side.getD 0 0 + l.side.getD 1 0) (planePair (f l))
  { n := n, cor := c.triangles.map fun t => t.map fun j => pts.getD j (0, 0),
    c := match c.strengthCells with
      | some s => s.map RatLit.toRat
      | none => Array.replicate n c.strength.toRat,
    s := match c.frictionCells with
      | some s => s.map RatLit.toRat
      | none => Array.replicate n (c.friction.getD ⟨0, 1⟩).toRat,
    live := forces (·.live), dead := forces (·.dead),
    body := planePair c.body, weight := planePair c.weight, nbr := nb,
    kinds := (Array.range n).map fun k => (Array.range 3).map fun i =>
      if nb.contains (k, i) then 0
      else if fix.contains #[k, i] then 2
      else if rol.contains #[k, i] then 3
      else 1 }

/-- The mesh of converted data. -/
def planeMeshOf (d : PlaneData) : TriCollapse.Mesh :=
  { base :=
      { n := d.n, p := fun k i => (d.cor.getD k #[]).getD i (0, 0),
        a := fun _ => 1, c := fun _ => 0, f := fun _ => [], uh := fun _ => [],
        sx := fun _ => [], sy := fun _ => [], g := [], nbr := fun k i => d.nbr.getD (k, i) (0, 0),
        kind := fun k i => (d.kinds.getD k #[]).getD i 4, fx := fun _ => [], fy := fun _ => [] },
    c := fun k => d.c.getD k 0, s := fun k => d.s.getD k 0,
    live := fun k i => d.live.getD (3 * k + i) (0, 0),
    dead := fun k i => d.dead.getD (3 * k + i) (0, 0),
    body := fun _ => d.body, weight := fun _ => d.weight }

/-- A checked stress field. -/
structure VerifiedPlaneLower (M : TriCollapse.Mesh) where
  /-- The load factor. -/
  factor : Rat
  /-- The stresses at the corners. -/
  stress : Stresses
  /-- **Proof**: the checks of the stress field. -/
  ok : M.stressOk stress factor = true

/-- A checked mechanism. -/
structure VerifiedPlaneUpper (M : TriCollapse.Mesh) where
  /-- The load factor. -/
  factor : Rat
  /-- The velocities at the corners. -/
  velocity : Velocities
  /-- **Proof**: the checks of the mechanism. -/
  ok : M.upperOk velocity factor = true

/-- A checked certificate. -/
structure VerifiedPlaneCollapse where
  /-- The mesh with its strength and loads. -/
  M : TriCollapse.Mesh
  /-- **Proof**: no two triangles overlap (the fast check, `sepFastQ`). -/
  sep : M.base.sepFastQ = true
  /-- **Proof**: no corner lies inside a side on the edge (the fast check). -/
  hang : M.base.hangFast = true
  /-- The checked stress field, if the certificate has one. -/
  lower : Option (VerifiedPlaneLower M)
  /-- The checked mechanism, if the certificate has one. -/
  upper : Option (VerifiedPlaneUpper M)

/-- Check the shape of a field: for each triangle, three corners of `m` numbers. -/
def checkCorners (nm : String) (A : Array (Array (Array RatLit))) (n m : Nat) :
    Except String Unit := do
  unless A.size = n do throw s!"{nm}: need {n} triangles, got {A.size}"
  for t in A, k in [0:n] do
    unless t.size = 3 do throw s!"{nm}[{k}]: need 3 corners, got {t.size}"
    for v in t, i in [0:3] do checkVector s!"{nm}[{k}][{i}]" v m

/-- Check the sizes and the indices of a certificate. -/
def checkPlaneShape (c : PlaneCollapseLit) : Except String Unit := do
  unless c.kind = "plane-collapse" do
    throw s!"kind: expected \"plane-collapse\", got \"{c.kind}\""
  checkVector "strength" #[c.strength] 1
  for p in c.nodes, j in [0:c.nodes.size] do checkVector s!"nodes[{j}]" p 2
  let sorted := (c.nodes.map fun q => planePair (some q)).qsort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  for j in [1:sorted.size] do
    if sorted[j]! == sorted[j - 1]! then
      throw s!"nodes: the point ({sorted[j]!.1}, {sorted[j]!.2}) appears twice (it would cut \
        the body there)"
  let n := c.triangles.size
  if n = 0 then throw "triangles: need at least one triangle"
  for t in c.triangles, k in [0:n] do
    unless t.size = 3 do throw s!"triangles[{k}]: need 3 corners, got {t.size}"
    for j in t do
      unless j < c.nodes.size do throw s!"triangles[{k}]: no node {j}"
  if let some s := c.strengthCells then checkVector "strengthCells" s n
  if let some s := c.friction then checkVector "friction" #[s] 1
  if let some s := c.frictionCells then checkVector "frictionCells" s n
  if let some b := c.body then checkVector "body" b 2
  if let some w := c.weight then checkVector "weight" w 2
  let nb := sidesShared c.triangles
  let mut used : Std.HashMap (Nat × Nat) Unit := {}
  let named := (c.fixed.getD #[]).map (("fixed", ·)) ++ (c.rollers.getD #[]).map (("rollers", ·))
    ++ (c.loads.getD #[]).map fun l => ("loads", l.side)
  for (nm, s) in named do
    unless s.size = 2 && s[0]! < n && s[1]! < 3 do
      throw s!"{nm}: {s} is not a side [triangle, side] with side 0, 1 or 2"
    if nb.contains (s[0]!, s[1]!) then
      throw s!"{nm}: side {s} is shared by two triangles, so it is not on the edge"
    if used.contains (s[0]!, s[1]!) then
      throw s!"{nm}: side {s} is listed twice (fixed, rollers and loads must not repeat a side)"
    used := used.insert (s[0]!, s[1]!) ()
  for l in c.loads.getD #[] do
    if let some v := l.live then checkVector s!"loads (side {l.side}).live" v 2
    if let some v := l.dead then checkVector s!"loads (side {l.side}).dead" v 2
  if let some L := c.lower then
    checkVector "lower.factor" #[L.factor] 1
    checkCorners "lower.stress" L.stress n 3
  if let some U := c.upper then
    checkVector "upper.factor" #[U.factor] 1
    checkCorners "upper.velocity" U.velocity n 2
  if c.lower.isNone && c.upper.isNone then
    throw "need `lower` (a stress field), `upper` (a velocity field) or both"

/-- The stresses of a certificate as fractions, at the corners of each triangle. -/
def planeStressData (A : Array (Array (Array RatLit))) : Array (Array (Rat × Rat × Rat)) :=
  A.map fun t => t.map fun v =>
    ((v.getD 0 ⟨0, 1⟩).toRat, (v.getD 1 ⟨0, 1⟩).toRat, (v.getD 2 ⟨0, 1⟩).toRat)

/-- The velocities of a certificate as fractions, at the corners of each triangle. -/
def planeVelocityData (A : Array (Array (Array RatLit))) : Array (Array (Rat × Rat)) :=
  A.map fun t => t.map fun v => planePair (some v)

/-- Values per corner as a function of the triangle and the corner. The data is converted once,
before this function is made: a function that converted it would do so at every call. -/
def planeAt {α : Type} (B : Array (Array α)) (zero : α) (k i : Nat) : α :=
  (B.getD k #[]).getD i zero

/-- Why a stress field fails (for the message). -/
def planeStressError (M : TriCollapse.Mesh) (s : Stresses) (lam : Rat) : Except String Unit := do
  for k in [0:M.base.n] do
    unless decide (0 < M.J k) do
      throw s!"triangle {k}: its corners must go counterclockwise (and not lie on a line)"
    unless M.materialOk k do
      throw s!"triangle {k}: the strength must be at least 0, and the friction (the sine of its \
        angle) from 0 to below 1"
    for i in [0:3] do
      unless M.geoOk k i do
        throw s!"triangle {k}, side {i}: the triangle on the other side does not match \
          (a side shared by more than two triangles?)"
      unless M.yieldOk s k i do
        throw s!"lower.stress: above the strength in triangle {k}, corner {i}: \
          √((σxx − σyy)² + 4 σxy²) > 2 c − (σxx + σyy) sin φ"
      unless M.stressSideOk s lam k i do
        throw s!"lower.stress: the forces do not balance on triangle {k}, side {i} (the \
          traction must match the neighbor's, or the load at the claimed factor)"
    unless M.stressTriOk s lam k do
      throw s!"lower.stress: not in balance inside triangle {k} (div σ + force per area ≠ 0)"

/-- Why a velocity field fails (for the message). -/
def planeVelocityError (M : TriCollapse.Mesh) (v : Velocities) : Except String Unit := do
  for k in [0:M.base.n] do
    unless decide (0 < M.J k) do
      throw s!"triangle {k}: its corners must go counterclockwise (and not lie on a line)"
    unless M.materialOk k do
      throw s!"triangle {k}: the strength must be at least 0, and the friction (the sine of its \
        angle) from 0 to below 1"
    for i in [0:3] do
      unless M.geoOk k i do
        throw s!"triangle {k}, side {i}: the triangle on the other side does not match \
          (a side shared by more than two triangles?)"
      unless M.velSideOk v k i do
        throw s!"upper.velocity: triangle {k}, side {i}: the jump does not follow the flow rule \
          (without friction no movement through the side; with friction it must open at least \
          tan φ times as far as it slips; through a roller no movement)"
    unless M.flowOk v k do
      throw s!"upper.velocity: triangle {k} does not follow the flow rule (∂vx/∂x + ∂vy/∂y must \
        be 0 without friction, and at least sin φ times the rate of shearing with it)"

/-- Check the stress field of a certificate. -/
def verifyPlaneLower (M : TriCollapse.Mesh) (L : PlaneLowerLit) :
    Except String (VerifiedPlaneLower M) := do
  let B := planeStressData L.stress
  let s : Stresses := planeAt B (0, 0, 0)
  let lam := L.factor.toRat
  if h : M.stressOk s lam = true then
    return ⟨lam, s, h⟩
  else
    planeStressError M s lam
    throw "lower: the check failed"

/-- Check the velocity field of a certificate. -/
def verifyPlaneUpper (M : TriCollapse.Mesh) (U : PlaneUpperLit) :
    Except String (VerifiedPlaneUpper M) := do
  let B := planeVelocityData U.velocity
  let v : Velocities := planeAt B (0, 0)
  let hi := U.factor.toRat
  if h : M.upperOk v hi = true then
    return ⟨hi, v, h⟩
  else
    planeVelocityError M v
    let w := M.work M.live M.body v
    unless decide (0 < w) do
      throw "upper.velocity: the live loads do no positive work on it, so it rules nothing out"
    throw s!"upper.factor is too low for this mechanism: the smallest it can prove is about \
      {showDecUp ((M.loss v - M.work M.dead M.weight v) / w) 9}"

/-- Validate a raw `plane-collapse` certificate. -/
def verifyPlaneCollapse (c : PlaneCollapseLit) : Except String VerifiedPlaneCollapse := do
  checkPlaneShape c
  let M := planeMeshOf (planeData c)
  if h : M.base.sepFastQ = true ∧ M.base.hangFast = true then
    let lower ← match c.lower with
      | some L => some <$> verifyPlaneLower M L
      | none => pure none
    let upper ← match c.upper with
      | some U => some <$> verifyPlaneUpper M U
      | none => pure none
    return ⟨M, h.1, h.2, lower, upper⟩
  else
    unless M.base.sepFastQ do
      if let some (a, b) := overlapPair M.base (M.base.gridEntries M.base.gridStepQ) then
        throw s!"triangles {min a b} and {max a b} overlap (no line separates them)"
    if let some (k, i, Z) := hangingCorner M.base then
      throw s!"triangle {k}, side {i}: the corner at ({Z.1}, {Z.2}) lies inside this side on \
        the edge (a hanging corner; split the side there)"
    throw "triangles: the check of the mesh failed"

/-- `verifyPlaneCollapse` of a certificate's JSON value. -/
def verifyPlaneCollapseOfJson (j : Json) : Except String VerifiedPlaneCollapse := do
  let c ← fromJson? (α := PlaneCollapseLit) j
  verifyPlaneCollapse c

/-- Parse a JSON string and `verifyPlaneCollapse` it. -/
def verifyPlaneCollapseJson (s : String) : Except String VerifiedPlaneCollapse := do
  let j ← Json.parse s
  verifyPlaneCollapseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CorePlaneCollapse

open Englib.Run Englib.Cert

/-- Checks `plane-collapse` certificates. -/
def checkPlaneCollapse : KindCheck := .json fun j => do
  let V ← verifyPlaneCollapseOfJson j
  let claim := match V.lower, V.upper with
    | some L, some U => s!"the collapse load factor lies in \
        [{showDec L.factor 9}, {showDecUp U.factor 9}]"
    | some L, none => s!"the body carries the load factor {showDec L.factor 9}"
    | none, some U => s!"no stress field carries a load factor above {showDecUp U.factor 9}"
    | none, none => "nothing"
  pure ("collapse-bounded",
    s!"  ({claim}, on {V.M.base.n} triangles; ",
    ["plane strain, and a rigid, perfectly plastic material of the stated strength and friction \
        with the associated flow rule (soils often dilate less than it says: then the upper bound \
        still holds, the lower one need not)",
      "the triangles make up the shape of the body, and the supports and loads are the right \
        ones (the checker proves that the triangles do not overlap, not that they match the \
        drawing)",
      "small displacements; buckling, fracture and loss of stability are not covered",
      "the upper bound is about stress fields that are continuous up to the sides of each \
        triangle (they may jump across sides)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "plane-collapse", check := checkPlaneCollapse }]

end Englib.Cert.Kinds.CorePlaneCollapse

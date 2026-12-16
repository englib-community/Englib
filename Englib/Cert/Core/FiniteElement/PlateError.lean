/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.PlateGoal
public import Englib.Cert.Basic

/-!
# Certificates: the error of a finite element solution on a rectangular plate

```json
{ "kind": "plate-error",
  "a": {"num": 50, "den": 1},
  "f": [[{"num": 200000, "den": 1}]],
  "x": [ ... ], "y": [ ... ],
  "uh": [[ <polynomial>, ... ], ...], "sx": [[ ... ]], "sy": [[ ... ]],
  "g": [[{"num": 20, "den": 1}]], "insulated": ["left"],
  "tol": {"num": 3, "den": 1000} }
```

The model is `−a (∂²u/∂x² + ∂²u/∂y²) + c u = f(x, y)` on the rectangle
`[x₀, x_N] × [y₀, y_M]`, or on the cells of it that are part of the plate: steady heat in a
plate, a membrane, torsion (`c = 0`), or one-group
neutron diffusion with a source (`c > 0`). `a`, `c` and `f` are the same everywhere, or are given
per cell in `aCells`, `cCells`, `fCells` for a plate of several materials. The edges named in
`insulated` (`"left"`, `"right"`, `"bottom"`, `"top"`) have no flow across them; the others are
held at `u = g`, a polynomial (0 if `g` is left out). For other shapes and edge conditions,
`cells[i][j]` says which cells are part of the plate (holes, notches, an L shape), and
`insulatedX[i][j]` (the side on the line `x = xᵢ` in row `j`) and `insulatedY[i][j]` (the side on
`y = yⱼ` in column `i`) say which sides are insulated; they matter only on the boundary of the
plate, so an edge can be held on one part and insulated on another. A polynomial in `x` and `y` is
a list of rows: row `k` holds the coefficients of `xᵏ y⁰, xᵏ y¹, …`. `x` and `y` are the grid
lines. `uh[i][j]` is the finite element solution on cell `[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁]`, and
`sx[i][j]`, `sy[i][j]` a balanced flux built by the producer.

The checker tests with exact fractions that `uh` is continuous and equals `g` on the held edges,
that the flux balances the load exactly in every cell, and that its normal part is continuous
across inner edges and 0 on insulated ones.
Then it proves that for **every** exact solution `u`, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (`Englib.Core.FiniteElement.Plate`). The
solution must be smooth inside each cell, with the same value and the same flow `a ∂u/∂n` on
both sides of every cell edge.

## Main definitions

* `Cert.PlateErrorLit`, `Cert.VerifiedPlateError`, `Cert.verifyPlateErrorJson`.

## Main statements

* `Cert.VerifiedPlateError.energy_le`: **the energy of the error is at most `tol²`**.

## Tags

certificate, JSON, finite elements, error bound, a posteriori, Prager–Synge, plate, Poisson
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- The quantity-of-interest part of a certificate (optional). -/
structure PlateGoalLit where
  /-- The weight `j`, one polynomial per cell: the quantity is `Σ ∫ j u`. -/
  weight : Array (Array (Array (Array RatLit)))
  /-- The finite element solution of the dual problem `−a Δz + c z = j`, per cell. -/
  zh : Array (Array (Array (Array RatLit)))
  /-- First part of the balanced flux of the dual problem. -/
  tx : Array (Array (Array (Array RatLit)))
  /-- Second part of the balanced flux of the dual problem. -/
  ty : Array (Array (Array (Array RatLit)))
  /-- Claimed lower end of the quantity. -/
  lo : RatLit
  /-- Claimed upper end of the quantity. -/
  hi : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure PlateErrorLit where
  /-- Must be `"plate-error"`. -/
  kind : String
  /-- Coefficient of `−Δu`. -/
  a : RatLit
  /-- The load, a polynomial in `x` and `y`. -/
  f : Array (Array RatLit)
  /-- Grid lines along `x`, increasing. -/
  x : Array RatLit
  /-- Grid lines along `y`, increasing. -/
  y : Array RatLit
  /-- The finite element solution, one polynomial per cell, `uh[i][j]`. -/
  uh : Array (Array (Array (Array RatLit)))
  /-- First part of the balanced flux, per cell. -/
  sx : Array (Array (Array (Array RatLit)))
  /-- Second part of the balanced flux, per cell. -/
  sy : Array (Array (Array (Array RatLit)))
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
  /-- `a` per cell, `aCells[i][j]`, for plates of several materials (replaces `a`). -/
  aCells : Option (Array (Array RatLit)) := none
  /-- `c` per cell (replaces `c`). -/
  cCells : Option (Array (Array RatLit)) := none
  /-- The load per cell (replaces `f`). -/
  fCells : Option (Array (Array (Array (Array RatLit)))) := none
  /-- The value of `u` on the held edges (0 if left out). -/
  g : Option (Array (Array RatLit)) := none
  /-- The insulated edges, among `"left"`, `"right"`, `"bottom"`, `"top"` (none if left out). -/
  insulated : Option (Array String) := none
  /-- Which cells are part of the plate, `cells[i][j]` (all if left out). Cells left out make
  holes, notches or an L shape. -/
  cells : Option (Array (Array Bool)) := none
  /-- Per side on the line `x = x i` in row `j`: insulated, `insulatedX[i][j]` (replaces
  `insulated` for those sides; a side left out is held). Matters only on the boundary. -/
  insulatedX : Option (Array (Array Bool)) := none
  /-- Per side on the line `y = y j` in column `i`: insulated, `insulatedY[i][j]`. -/
  insulatedY : Option (Array (Array Bool)) := none
  /-- The claimed bound on the energy norm of the error. -/
  tol : RatLit
  /-- A quantity of interest and its claimed range (optional). -/
  goal : Option PlateGoalLit := none
  deriving FromJson, ToJson

/-- A polynomial in `x` and `y` from its JSON rows. -/
def poly2Of (p : Array (Array RatLit)) : List (List ℚ) :=
  (p.map fun r => (r.map RatLit.toRat).toList).toList

/-- The polynomial of cell `(i, j)`; `[]` (zero) outside the grid. -/
def cellPoly (A : Array (Array (Array (Array RatLit)))) (i j : ℕ) : List (List ℚ) :=
  poly2Of ((A.getD i #[]).getD j #[])

/-- The plate described by a certificate. -/
def plateOf (c : PlateErrorLit) : Hypercircle2.Plate :=
  let ins := c.insulated.getD #[]
  let N := c.x.size - 1
  let M := c.y.size - 1
  let flag (A : Array (Array Bool)) (d : Bool) (i j : ℕ) : Bool := (A.getD i #[]).getD j d
  let inside : ℕ → ℕ → Bool := match c.cells with
    | some A => flag A false
    | none => fun _ _ => true
  let insX : ℕ → ℕ → Bool := match c.insulatedX with
    | some A => flag A false
    | none => fun i _ => (i == 0 && ins.contains "left") || (i == N && ins.contains "right")
  let insY : ℕ → ℕ → Bool := match c.insulatedY with
    | some A => flag A false
    | none => fun _ j => (j == 0 && ins.contains "bottom") || (j == M && ins.contains "top")
  let a : ℕ → ℕ → ℚ := match c.aCells with
    | some A => fun i j => ((A.getD i #[]).getD j ⟨0, 1⟩).toRat
    | none => fun _ _ => c.a.toRat
  let cc : ℕ → ℕ → ℚ := match c.cCells with
    | some A => fun i j => ((A.getD i #[]).getD j ⟨0, 1⟩).toRat
    | none => fun _ _ => (c.c.getD ⟨0, 1⟩).toRat
  let f : ℕ → ℕ → List (List ℚ) := match c.fCells with
    | some F => cellPoly F
    | none => fun _ _ => poly2Of c.f
  ⟨a, f, N, M, fun i => (c.x.getD i ⟨0, 1⟩).toRat,
    fun j => (c.y.getD j ⟨0, 1⟩).toRat, cellPoly c.uh, cellPoly c.sx, cellPoly c.sy,
    poly2Of (c.g.getD #[]), inside, insX, insY, cc⟩

/-- A checked certificate. -/
structure VerifiedPlateError where
  /-- The plate. -/
  P : Hypercircle2.Plate
  /-- The bound on the energy norm of the error. -/
  tol : ℚ
  /-- **Proof**: the checks of `Hypercircle2.Plate.ok`. -/
  ok : P.ok = true
  /-- **Proof**: `η² ≤ tol²`. -/
  bound : P.eta2 ≤ tol ^ 2

/-- **The energy of the error is at most `tol²`**: for every exact solution `u` (smooth inside
each cell, with the same value and flow on both sides of every cell edge, `u = g` on the held
sides and no flow across the insulated ones: `Hypercircle2.Plate.Sol`),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the cells of the plate. -/
theorem VerifiedPlateError.energy_le (V : VerifiedPlateError) (S : V.P.Sol) :
    ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
      (if V.P.inside i j then S.energy i j else 0) ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le (Hypercircle2.Plate.facts V.ok)).trans (by exact_mod_cast V.bound)

/-- A square root of `q ≥ 0`, rounded up to 9 decimals (for messages only). -/
def plateSqrtUp (q : ℚ) : ℚ := ((Nat.sqrt (q * 10 ^ 18).ceil.toNat + 1 : ℕ) : ℚ) / 10 ^ 9

/-- Validate a raw `plate-error` certificate. -/
def verifyPlateError (c : PlateErrorLit) : Except String VerifiedPlateError := do
  unless c.kind = "plate-error" do throw s!"kind: expected \"plate-error\", got \"{c.kind}\""
  checkVector "a" #[c.a] 1
  checkVector "tol" #[c.tol] 1
  checkVector "x" c.x c.x.size
  checkVector "y" c.y c.y.size
  for r in c.f, k in [0:c.f.size] do checkVector s!"f[{k}]" r r.size
  for r in c.g.getD #[], k in [0:(c.g.getD #[]).size] do checkVector s!"g[{k}]" r r.size
  for nm in c.insulated.getD #[] do
    unless ["left", "right", "bottom", "top"].contains nm do
      throw s!"insulated: unknown edge \"{nm}\" (use left, right, bottom, top)"
  if c.x.size < 2 then throw "x: need at least two grid lines"
  if c.y.size < 2 then throw "y: need at least two grid lines"
  let N := c.x.size - 1
  let M := c.y.size - 1
  for (nm, A) in [("uh", c.uh), ("sx", c.sx), ("sy", c.sy)] do
    unless A.size = N do throw s!"{nm}: need {N} columns of cells, got {A.size}"
    for col in A, i in [0:N] do
      unless col.size = M do throw s!"{nm}[{i}]: need {M} cells, got {col.size}"
      for p in col, j in [0:M] do
        for r in p, k in [0:p.size] do checkVector s!"{nm}[{i}][{j}][{k}]" r r.size
  for (nm, A) in [("aCells", c.aCells), ("cCells", c.cCells)] do
    if let some A := A then
      unless A.size = N do throw s!"{nm}: need {N} columns of cells, got {A.size}"
      for col in A, i in [0:N] do
        checkVector s!"{nm}[{i}]" col M
  if let some F := c.fCells then
    unless F.size = N do throw s!"fCells: need {N} columns of cells, got {F.size}"
    for col in F, i in [0:N] do
      unless col.size = M do throw s!"fCells[{i}]: need {M} cells, got {col.size}"
      for p in col, j in [0:M] do
        for r in p, k in [0:p.size] do checkVector s!"fCells[{i}][{j}][{k}]" r r.size
  for (nm, A, n, m) in [("cells", c.cells, N, M), ("insulatedX", c.insulatedX, N + 1, M),
      ("insulatedY", c.insulatedY, N, M + 1)] do
    if let some A := A then
      unless A.size = n do throw s!"{nm}: need {n} columns, got {A.size}"
      for col in A, i in [0:n] do
        unless col.size = m do throw s!"{nm}[{i}]: need {m} entries, got {col.size}"
  let P := plateOf c
  let tol := c.tol.toRat
  for i in [0:N] do
    for j in [0:M] do
      unless P.inside i j do continue
      unless decide (0 < P.a i j) do throw s!"a: must be above 0 (cell ({i}, {j}))"
      unless decide (0 ≤ P.c i j) do throw s!"c: must be at least 0 (cell ({i}, {j}))"
  unless decide (0 < tol) do throw "tol: must be above 0"
  for i in [0:N] do
    unless decide (P.x i < P.x (i + 1)) do throw "x: must increase"
  for j in [0:M] do
    unless decide (P.y j < P.y (j + 1)) do throw "y: must increase"
  for i in [0:N] do
    for j in [0:M] do
      unless P.inside i j do continue
      unless Poly2.isZero (Poly2.add (Poly2.add (Poly2.add (Poly2.dx (P.sx i j))
          (Poly2.dy (P.sy i j))) (P.f i j)) (Poly2.smul (-P.c i j) (P.uh i j))) do
        throw s!"cell ({i}, {j}): the flux does not balance the load \
          (∂sx/∂x + ∂sy/∂y ≠ c uh − f)"
      unless P.cellOk i j do
        throw s!"cell ({i}, {j}): uh is not continuous or differs from g on a held edge, or \
          the normal flux jumps across an edge or is not 0 on an insulated one"
  unless (List.range N).any fun i => (List.range M).any fun j => P.inside i j do
    throw "cells: no cell is part of the plate"
  unless P.ok do throw "the check failed"
  let e2 := P.eta2
  unless decide (e2 ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (plateSqrtUp e2) 9}"
  if h : P.ok = true ∧ P.eta2 ≤ tol ^ 2 then
    return ⟨P, tol, h.1, h.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyPlateError` it. -/
def verifyPlateErrorJson (s : String) : Except String VerifiedPlateError := do
  let j ← Json.parse s
  let c ← fromJson? (α := PlateErrorLit) j
  verifyPlateError c

/-! ### A quantity of interest -/

/-- A checked range for a quantity of interest. -/
structure VerifiedPlateGoal where
  /-- The plate. -/
  P : Hypercircle2.Plate
  /-- The weight. -/
  jl : ℕ → ℕ → List (List ℚ)
  /-- The dual finite element solution. -/
  zh : ℕ → ℕ → List (List ℚ)
  /-- First part of the dual flux. -/
  tx : ℕ → ℕ → List (List ℚ)
  /-- Second part of the dual flux. -/
  ty : ℕ → ℕ → List (List ℚ)
  /-- Lower end. -/
  lo : ℚ
  /-- Upper end. -/
  hi : ℚ
  /-- **Proof**: the checks of the plate. -/
  ok : P.ok = true
  /-- **Proof**: the checks of the dual plate. -/
  okD : (P.dual jl zh tx ty).ok = true
  /-- **Proof**: `lo ≤ J_h ≤ hi`. -/
  hlo : lo ≤ P.goalVal jl zh ∧ P.goalVal jl zh ≤ hi
  /-- **Proof**: `η² η*² ≤ m²`, with `m` the distance from `J_h` to the nearer end. -/
  bound : P.eta2 * (P.dual jl zh tx ty).eta2 ≤
    min (P.goalVal jl zh - lo) (hi - P.goalVal jl zh) ^ 2

/-- **The quantity of interest lies in `[lo, hi]`**: for every exact solution `u` of the plate
and every exact solution `z` of the dual plate (both smooth inside each cell and matching
across cell edges, `Hypercircle2.Plate.Sol`), `lo ≤ Σ ∫ j u ≤ hi`, the sum over the cells of
the plate. -/
theorem VerifiedPlateGoal.within (V : VerifiedPlateGoal) (S : V.P.Sol)
    (Z : (V.P.dual V.jl V.zh V.tx V.ty).Sol) :
    (V.lo : ℝ) ≤ ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
        (if V.P.inside i j then ∫ z in V.P.cell i j, Poly2.ev (V.jl i j) z * S.u i j z else 0) ∧
      ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
        (if V.P.inside i j then ∫ z in V.P.cell i j, Poly2.ev (V.jl i j) z * S.u i j z else 0) ≤
        V.hi := by
  have h := Hypercircle2.Plate.goal_le (Hypercircle2.Plate.facts V.ok)
    (Hypercircle2.Plate.facts V.okD) S Z
  set J := ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
    (if V.P.inside i j then ∫ z in V.P.cell i j, Poly2.ev (V.jl i j) z * S.u i j z else 0)
  set m := min (V.P.goalVal V.jl V.zh - V.lo) (V.hi - V.P.goalVal V.jl V.zh)
  have hm1 : m ≤ V.P.goalVal V.jl V.zh - V.lo := min_le_left _ _
  have hm2 : m ≤ V.hi - V.P.goalVal V.jl V.zh := min_le_right _ _
  have hm0 : 0 ≤ m := le_min (by linarith [V.hlo.1]) (by linarith [V.hlo.2])
  have hb : ((V.P.eta2 * (V.P.dual V.jl V.zh V.tx V.ty).eta2 : ℚ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast V.bound
  push_cast at hb
  have hsq : (J - V.P.goalVal V.jl V.zh) ^ 2 ≤ (m : ℝ) ^ 2 := h.trans hb
  have m0 : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have m1 : (m : ℝ) ≤ V.P.goalVal V.jl V.zh - V.lo := by exact_mod_cast hm1
  have m2 : (m : ℝ) ≤ V.hi - V.P.goalVal V.jl V.zh := by exact_mod_cast hm2
  have up : J - V.P.goalVal V.jl V.zh ≤ m := by nlinarith
  have dn : -(m : ℝ) ≤ J - V.P.goalVal V.jl V.zh := by nlinarith
  constructor <;> linarith

/-- Check the cells of a plate and say which one fails (for messages). -/
def plateCellErrors (what : String) (P : Hypercircle2.Plate) : Except String Unit := do
  for i in [0:P.N] do
    for j in [0:P.M] do
      unless P.inside i j do continue
      unless Poly2.isZero (Poly2.add (Poly2.add (Poly2.add (Poly2.dx (P.sx i j))
          (Poly2.dy (P.sy i j))) (P.f i j)) (Poly2.smul (-P.c i j) (P.uh i j))) do
        throw s!"{what}cell ({i}, {j}): the flux does not balance the load"
      unless P.cellOk i j do
        throw s!"{what}cell ({i}, {j}): the solution is not continuous or not 0 on a held edge, \
          or the flux jumps across an edge or is not 0 on an insulated one"

/-- Validate the `goal` of a raw `plate-error` certificate; `none` when it has none. -/
def verifyPlateGoal (c : PlateErrorLit) : Except String (Option VerifiedPlateGoal) := do
  let some g := c.goal | return none
  let V ← verifyPlateError c
  let P := V.P
  for (nm, A) in [("weight", g.weight), ("zh", g.zh), ("tx", g.tx), ("ty", g.ty)] do
    unless A.size = P.N do throw s!"goal.{nm}: need {P.N} columns of cells, got {A.size}"
    for col in A, i in [0:P.N] do
      unless col.size = P.M do throw s!"goal.{nm}[{i}]: need {P.M} cells, got {col.size}"
      for p in col, j in [0:P.M] do
        for r in p, k in [0:p.size] do checkVector s!"goal.{nm}[{i}][{j}][{k}]" r r.size
  checkVector "goal.lo" #[g.lo, g.hi] 2
  let jl := cellPoly g.weight
  let zh := cellPoly g.zh
  let tx := cellPoly g.tx
  let ty := cellPoly g.ty
  let D := P.dual jl zh tx ty
  plateCellErrors "goal: dual problem, " D
  unless D.ok do throw "goal: the dual problem fails its checks"
  let jh := P.goalVal jl zh
  let lo := g.lo.toRat
  let hi := g.hi.toRat
  unless decide (lo ≤ jh ∧ jh ≤ hi) do
    throw s!"goal: the computed value {showDec jh 9} is outside [{showDec lo 9}, {showDec hi 9}]"
  let e2 := P.eta2 * D.eta2
  unless decide (e2 ≤ min (jh - lo) (hi - jh) ^ 2) do
    throw s!"goal: the range may be too narrow: the value is {showDec jh 9} and the smallest \
      half-width that can be proved is about {showDecUp (plateSqrtUp e2) 9}"
  if h : P.ok = true ∧ D.ok = true ∧ (lo ≤ jh ∧ jh ≤ hi) ∧ e2 ≤ min (jh - lo) (hi - jh) ^ 2 then
    return some ⟨P, jl, zh, tx, ty, lo, hi, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    throw "goal: the check failed"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CorePlateError

open Englib.Run Englib.Cert

/-- Checks `plate-error` certificates. -/
def checkPlateError : KindCheck := .simple fun contents => do
  let V ← verifyPlateErrorJson contents
  let lit ← (Json.parse contents >>= fromJson? (α := PlateErrorLit))
  let G ← verifyPlateGoal lit
  let goal := match G with
    | some G => s!"; for every exact solution, Σ ∫ weight · u lies in [{showDec G.lo 9}, \
        {showDecUp G.hi 9}]"
    | none => ""
  pure ("error-bounded",
    s!"  (the energy of the error of every exact solution, \
      Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²), is at most {showDecUp V.tol 9}², \
      on {V.P.N} × {V.P.M} cells{goal}); ",
    ["the equation -a Δu + c u = f, its constants, its load and its edge conditions are the \
        right model",
      "the exact solution is smooth inside each cell (continuous second derivatives), with \
        the same value and flow on both sides of each cell edge",
      if lit.goal.isSome then "the dual problem (load = weight, held edges at 0) has an exact \
        solution of the same kind"
      else "the bound is on the energy of the error, not on the error at each point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "plate-error", check := checkPlateError }]

end Englib.Cert.Kinds.CorePlateError

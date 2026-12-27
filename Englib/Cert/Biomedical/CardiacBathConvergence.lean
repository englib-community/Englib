/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.CardiacEpConvergence

/-!
# Bidomain-with-bath solver verification certificates (JSON)

A `cardiac-bath-convergence` certificate gives the transmembrane voltage `V` and the
extracellular potential `φ_e` computed by a bidomain solver for one of the FDA
bidomain-with-bath test problems (FDA/CDRH, *Verification Test Problems Cardiac
Electrophysiology Modeling Software*, 2023, Section 3.3; `Englib.Biomedical.CardiacTestProblems`,
namespace `Bath`) at a time `T`, on structured grids refined from coarse to fine. The tissue is
`0 ≤ x₁ ≤ 1`, between bath slabs on `[−1, 0]` and `[1, 2]`; the other coordinates, if any, are in
`[0, 1]`. The checker computes the exact `V` and `φ_e` itself, with proved rational bounds of `π`,
`√2`, `cos` and `√`, finds the largest nodal error of each field on each grid, and checks that on
the two finest grids the observed order of each is within `tolerance` of `formalOrder`
(`Englib.Verification.observedOrder`).

`φ_e` is defined up to a function of time `C(t)`. With the ground electrode (`"ground": true`,
`φ_e = 0` at `x₁ = −1`) it is compared as it is; otherwise the value at the first node (which
must be at `x₁ = −1`) is subtracted from every value first, which gives the grounded solution.

```json
{ "kind": "cardiac-bath-convergence", "problem": "bath-1d", "ground": true, "time": {...},
  "formalOrder": {...}, "tolerance": {...},
  "levels": [ { "spacing": {...}, "axes": [[x₀, x₁, ...]], "phiE": [...], "V": [...] }, ... ] }
```

`axes` lists the coordinates along each direction (the first from `−1` to `2`); `phiE` lists the
values at every node, the last direction varying fastest; `V` the values at the nodes of the
tissue (`0 ≤ x₁ ≤ 1`), in the same order.

## Main definitions

* `Cert.CardiacBathLit`, `Cert.VerifiedCardiacBath`, `Cert.verifyCardiacBathJson`.
* `Cert.CardiacBath.aIv`, `vIv`, `phiIv`: the bounds of the exact solution.

## Main statements

In `Englib.Cert.Biomedical.CardiacBathConvergence.Meaning`: the bounds hold for the exact
solution of `CardiacTestProblems.Bath`, and the observed orders of `V` and `φ_e` are within the
tolerance.

## Tags

certificate, JSON, cardiac electrophysiology, bidomain, bath, code verification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

namespace CardiacBath

open Englib Englib.TrigBounds CardiacEp

/-- The stimulus current at the bath edges, `α = 0.01` (FDA 2023, Section 3.3). -/
@[macro_inline] def alpha : Rat := 1 / 100

/-- `s` in `σ_i = s / π²` along `x₁`, `1.1` (FDA 2023, Section 3.3). -/
@[macro_inline] def sFibre : Rat := 11 / 10

/-- Bounds of `√2`. -/
@[macro_inline] def sqrt2Iv : Interval Rat := ⟨SqrtBounds.lo 2, SqrtBounds.hi 2⟩

/-- Bounds of `π`. -/
@[macro_inline] def piIv : Interval Rat := ⟨piLo, piHi⟩

/-- Bounds of `κ = 1/√2 = √2 / 2` (FDA 2023, Section 3.3: `k = 1/√2`). -/
@[macro_inline] def kappaIv : Interval Rat := Interval.mulQ (Interval.constQ (1 / 2)) sqrt2Iv

/-- Bounds of `a = α / σ_e`: with `σ_e = (1 − κ) σ_i / κ` and `κ = 1/√2`,
`a = α π² (1 + √2) / s`. -/
@[macro_inline] def aIv : Interval Rat :=
  Interval.mulQ (Interval.constQ (alpha / sFibre))
    (Interval.mulQ (Interval.mulQ piIv piIv) (Interval.addQ (Interval.constQ 1) sqrt2Iv))

/-- Bounds of `b = α / σ_b = 2 a` (`σ_b = σ_e / 2`, FDA 2023, Section 3.3). -/
@[macro_inline] def bIv : Interval Rat := Interval.mulQ (Interval.constQ 2) aIv

/-- Bounds of the exact `V = √(1 + T) cos(π x) − a x` at a node `(x, cos lo, cos hi)`. -/
def vIv (T : Rat) (e : Entry) : Interval Rat :=
  Interval.subQ (Interval.mulQ (sqrtIv T) ⟨e.2.1, e.2.2⟩) (Interval.mulQ aIv (Interval.constQ e.1))

/-- Bounds of the grounded constant `C = κ √(1 + T) + b`. -/
def cIv (T : Rat) : Interval Rat := Interval.addQ (Interval.mulQ kappaIv (sqrtIv T)) bIv

/-- Bounds of the exact grounded `φ_e` at a node `(x, cos lo, cos hi)`: `−κ √(1 + T) + b x + C`
for `x < 0`, `−κ √(1 + T) cos(π x) + a x + C` for `0 ≤ x ≤ 1`, `κ √(1 + T) + a + b (x − 1) + C`
for `x > 1`. -/
def phiIv (T : Rat) (e : Entry) : Interval Rat :=
  let s := Interval.mulQ kappaIv (sqrtIv T)
  let body :=
    if e.1 < 0 then Interval.addQ (Interval.negQ s) (Interval.mulQ bIv (Interval.constQ e.1))
    else if e.1 ≤ 1 then
      Interval.addQ (Interval.negQ (Interval.mulQ s ⟨e.2.1, e.2.2⟩))
        (Interval.mulQ aIv (Interval.constQ e.1))
    else Interval.addQ (Interval.addQ s aIv) (Interval.mulQ bIv (Interval.constQ (e.1 - 1)))
  Interval.addQ body (cIv T)

/-- A grid: spacing, the first direction with the bounds of `cos(π x)`, the number of nodes for
each value of `x₁`, and the computed values. -/
structure BathGrid where
  /-- Mesh spacing. -/
  h : Rat
  /-- The coordinates along `x₁`, with the bounds of `cos(π x)`. -/
  xs : List Entry
  /-- The number of nodes for each `x₁` (the product of the sizes of the other directions). -/
  m : Nat
  /-- Computed `V` at the tissue nodes. -/
  v : List Rat
  /-- Computed `φ_e` at every node. -/
  phi : List Rat

/-- Every node, given by its `x₁`, the last direction varying fastest. -/
def BathGrid.nodes (L : BathGrid) : List Entry := L.xs.flatMap fun e => List.replicate L.m e

/-- The tissue nodes (`0 ≤ x₁ ≤ 1`), in the same order. -/
def BathGrid.tissue (L : BathGrid) : List Entry :=
  L.nodes.filter fun e => decide (0 ≤ e.1 ∧ e.1 ≤ 1)

/-- The values of `φ_e` compared with the grounded solution: as they are with the ground
electrode, or minus the first value (at `x₁ = −1`) otherwise. -/
def BathGrid.phiRel (ground : Bool) (L : BathGrid) : List Rat :=
  if ground then L.phi else L.phi.map (· - L.phi.headD 0)

/-- Upper bound of the largest error of `V`. -/
def vHi (T : Rat) (L : BathGrid) : Rat :=
  (L.tissue.zip L.v).foldr (fun p acc => max (errHi p.2 (vIv T p.1)) acc) 0

/-- Lower bound of the largest error of `V`. -/
def vLo (T : Rat) (L : BathGrid) : Rat :=
  (L.tissue.zip L.v).foldr (fun p acc => max (errLo p.2 (vIv T p.1)) acc) 0

/-- Upper bound of the largest error of `φ_e`. -/
def phiHi (g : Bool) (T : Rat) (L : BathGrid) : Rat :=
  (L.nodes.zip (L.phiRel g)).foldr (fun p acc => max (errHi p.2 (phiIv T p.1)) acc) 0

/-- Lower bound of the largest error of `φ_e`. -/
def phiLo (g : Bool) (T : Rat) (L : BathGrid) : Rat :=
  (L.nodes.zip (L.phiRel g)).foldr (fun p acc => max (errLo p.2 (phiIv T p.1)) acc) 0

/-- A grid is consistent: right bounds of `cos(π x)`, one value per node. -/
def LevelOk (L : BathGrid) : Prop :=
  (∀ e ∈ L.xs, EntryOk 1 e) ∧ L.tissue.length = L.v.length ∧ L.nodes.length = L.phi.length

instance (L : BathGrid) : Decidable (LevelOk L) := by unfold LevelOk; infer_instance

end CardiacBath

open CardiacEp CardiacBath

/-- One grid in JSON. -/
structure CardiacBathLevelLit where
  /-- Mesh spacing. -/
  spacing : RatLit
  /-- Coordinates along each direction. -/
  axes : Array (Array RatLit)
  /-- Computed `φ_e` at every node, the last direction varying fastest. -/
  phiE : Array RatLit
  /-- Computed `V` at the tissue nodes (`0 ≤ x₁ ≤ 1`), in the same order. -/
  V : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `cardiac-bath-convergence` certificate. -/
structure CardiacBathLit where
  /-- Must be `"cardiac-bath-convergence"`. -/
  kind : String
  /-- `bath-1d`, `bath-2d` or `bath-3d` (FDA 2023, Section 3.3). -/
  problem : String
  /-- Whether the solver grounds `φ_e = 0` at `x₁ = −1` (the ground electrode variant). -/
  ground : Bool
  /-- Time of the comparison (at least 0). -/
  time : RatLit
  /-- Formal order of convergence of the solver in the refinement parameter. -/
  formalOrder : RatLit
  /-- Largest accepted difference between observed and formal order. -/
  tolerance : RatLit
  /-- The grids, coarse to fine. -/
  levels : Array CardiacBathLevelLit
  /-- Name of the solver (for the report). -/
  solver : Option String := none
  deriving FromJson, ToJson, Repr

/-- The whole check: bounds of `√(1 + T)` and `√2`, consistent grids, and the order of `V` and of
`φ_e` on the two finest grids. -/
def CardiacBathCheck (g : Bool) (T : Rat) (levels : List BathGrid) (c f : BathGrid)
    (pf tol : Rat) : Prop :=
  0 ≤ T ∧ SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T)) (SqrtBounds.hi (1 + T)) ∧
    SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2) ∧
    (∀ L ∈ levels, LevelOk L) ∧ LevelOk c ∧ LevelOk f ∧
    CardiacOrderCheck c.h f.h (vLo T c) (vHi T c) (vLo T f) (vHi T f) pf tol ∧
    CardiacOrderCheck c.h f.h (phiLo g T c) (phiHi g T c) (phiLo g T f) (phiHi g T f) pf tol

instance (g : Bool) (T : Rat) (levels : List BathGrid) (c f : BathGrid) (pf tol : Rat) :
    Decidable (CardiacBathCheck g T levels c f pf tol) := by
  unfold CardiacBathCheck; infer_instance

/-- A verified `cardiac-bath-convergence` certificate. -/
structure VerifiedCardiacBath where
  /-- Problem name. -/
  problem : String
  /-- Whether `φ_e` is grounded at `x₁ = −1` by the solver. -/
  ground : Bool
  /-- Time. -/
  T : Rat
  /-- All grids, coarse to fine. -/
  levels : List BathGrid
  /-- The second finest grid. -/
  c : BathGrid
  /-- The finest grid. -/
  f : BathGrid
  /-- Formal order. -/
  pf : Rat
  /-- Tolerance. -/
  tol : Rat
  /-- **Proof** of the check. -/
  ok : CardiacBathCheck ground T levels c f pf tol

/-- The dimension of an FDA bath problem, or `none`. -/
def cardiacBathDim : String → Option Nat
  | "bath-1d" => some 1
  | "bath-2d" => some 2
  | "bath-3d" => some 3
  | _ => none

/-- Validate a raw `cardiac-bath-convergence` certificate. -/
def verifyCardiacBath (cert : CardiacBathLit) : Except String VerifiedCardiacBath := do
  unless cert.kind = "cardiac-bath-convergence" do
    throw s!"kind: expected \"cardiac-bath-convergence\", got \"{cert.kind}\""
  let some d := cardiacBathDim cert.problem
    | throw s!"problem: \"{cert.problem}\" is not one of bath-1d, bath-2d, bath-3d"
  checkVector "time, formalOrder, tolerance" #[cert.time, cert.formalOrder, cert.tolerance] 3
  let T := cert.time.toRat
  unless decide (0 ≤ T) do throw "time: must be at least 0"
  let n := cert.levels.size
  unless 2 ≤ n do throw s!"levels: at least two grids needed, got {n}"
  let mut levels : List BathGrid := []
  for L in cert.levels, i in [0:n] do
    checkVector s!"levels[{i}].spacing" #[L.spacing] 1
    unless decide (0 < L.spacing.toRat) do throw s!"levels[{i}].spacing: must be positive"
    unless L.axes.size = d do
      throw s!"levels[{i}].axes: {L.axes.size} directions for a problem in {d}"
    let mut m := 1
    for ax in L.axes, j in [0:d] do
      unless 0 < ax.size do throw s!"levels[{i}].axes[{j}]: no coordinates"
      checkVector s!"levels[{i}].axes[{j}]" ax ax.size
      let (lo, hi) : Rat × Rat := if j = 0 then (-1, 2) else (0, 1)
      for a in ax do
        unless decide (lo ≤ a.toRat ∧ a.toRat ≤ hi) do
          throw s!"levels[{i}].axes[{j}]: {showShort a.toRat} is outside the domain \
            [{showShort lo}, {showShort hi}]"
      if j ≠ 0 then m := m * ax.size
    let x0 := (L.axes.getD 0 #[]).toList.map RatLit.toRat
    unless x0.headD 0 = -1 do
      throw s!"levels[{i}].axes[0]: must start at x = -1, the edge of the bath"
    let xs := x0.map fun a => (a, TrigBounds.cosPiLoQ a, TrigBounds.cosPiHiQ a)
    let G : BathGrid := ⟨L.spacing.toRat, xs, m, L.V.toList.map RatLit.toRat,
      L.phiE.toList.map RatLit.toRat⟩
    unless L.phiE.size = G.nodes.length do
      throw s!"levels[{i}].phiE: {L.phiE.size} values for {G.nodes.length} nodes"
    checkVector s!"levels[{i}].phiE" L.phiE L.phiE.size
    unless L.V.size = G.tissue.length do
      throw s!"levels[{i}].V: {L.V.size} values for {G.tissue.length} tissue nodes"
    checkVector s!"levels[{i}].V" L.V L.V.size
    levels := levels ++ [G]
  let dflt : BathGrid := ⟨0, [], 0, [], []⟩
  for i in [1:n] do
    unless decide ((levels.getD i dflt).h < (levels.getD (i - 1) dflt).h) do
      throw s!"levels[{i}].spacing: the grids go from coarse to fine"
  let c := levels.getD (n - 2) dflt
  let f := levels.getD (n - 1) dflt
  let pf := cert.formalOrder.toRat
  let tol := cert.tolerance.toRat
  let g := cert.ground
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  if hok : CardiacBathCheck g T levels c f pf tol then
    pure ⟨cert.problem, g, T, levels, c, f, pf, tol, hok⟩
  else
    unless decide (SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T)) (SqrtBounds.hi (1 + T)) ∧
        SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2)) do
      throw "internal: square root bounds"
    unless decide (LevelOk c ∧ LevelOk f ∧ ∀ L ∈ levels, LevelOk L) do
      throw "internal: grid tables"
    let fl (q : Rat) : Float := Float.ofInt (q * 2 ^ 64).floor / Float.ofNat (2 ^ 64)
    let ord (ec ef : Rat) : Float := Float.log (fl ec / fl ef) / Float.log (fl (c.h / f.h))
    let field (name : String) (cLo cHi fLo fHi : Rat) : Except String Unit := do
      unless decide (0 < cLo ∧ 0 < fLo) do
        throw s!"levels: the error of {name} on a fine grid is too small to be resolved by the \
          bounds of the exact solution"
      unless decide (CardiacOrderCheck c.h f.h cLo cHi fLo fHi pf tol) do
        throw s!"observed order of {name} on the two finest grids ≈ \
          {showFloat3Cardiac (ord cHi fHi)} (largest nodal errors {showShort cHi} and \
          {showShort fHi}), not within {showShort tol} of the formal order {showShort pf}"
    field "V" (vLo T c) (vHi T c) (vLo T f) (vHi T f)
    field "phiE" (phiLo g T c) (phiHi g T c) (phiLo g T f) (phiHi g T f)
    throw "internal: the check failed for a reason not found"

/-- `verifyCardiacBath` of a certificate's JSON value. -/
def verifyCardiacBathOfJson (j : Json) : Except String VerifiedCardiacBath := do
  let cert ← fromJson? (α := CardiacBathLit) j
  verifyCardiacBath cert

/-- Parse a JSON string and `verifyCardiacBath` it. -/
def verifyCardiacBathJson (s : String) : Except String VerifiedCardiacBath := do
  let j ← Json.parse s
  verifyCardiacBathOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalCardiacBathConvergence

open Englib.Run Englib.Cert Englib.Cert.CardiacBath

/-- Checks `cardiac-bath-convergence` certificates. -/
def checkCardiacBath : KindCheck := .json fun j => do
  let V ← verifyCardiacBathOfJson j
  let errs := ", ".intercalate (V.levels.map fun L =>
    s!"h = {showShort L.h}: V {showShort (vHi V.T L)}, phiE {showShort (phiHi V.ground V.T L)}")
  pure ("converges",
    s!"  ({V.problem}, FDA 2023, {if V.ground then "ground electrode" else "phiE at x = -1 \
      subtracted"}; largest nodal errors at t = {showShort V.T}: {errs}; ",
    ["the values are those of the solver on the FDA test problem (the checker trusts them)",
      "V and phiE at the nodes are compared, not u",
      "a non-physiological cell model: the solver's equations are verified, not a heart model",
      "at least four grids in the asymptotic range"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cardiac-bath-convergence", check := checkCardiacBath }]

end Englib.Cert.Kinds.BiomedicalCardiacBathConvergence

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Linear.Program.Defs

/-!
# Optimal plan certificates (JSON)

An `lp-optimal` certificate claims that a plan `x` is the cheapest, within `gap`, of all plans
with `A x ≥ b` and `x ≥ 0` (the cheapest mix, the cheapest dispatch, the cheapest cutting plan).
The solver also sends the prices `y` of the constraints (its dual solution).

```json
{ "kind": "lp-optimal", "A": [[]], "b": [], "c": [], "x": [], "y": [], "gap": {} }
```

The checker verifies that `x` meets the constraints, that `y ≥ 0` with `yᵀ A ≤ c`, and that
`c ⬝ x − b ⬝ y ≤ gap`. Constraints of the form `≤` are written as `≥` by changing signs, and an
equality as two inequalities.

## Main definitions

* `Cert.LPOptimalLit`, `Cert.VerifiedLPOptimal`, `Cert.verifyLPOptimalJson`.

## Main statements

* `Cert.VerifiedLPOptimal.near_optimal`: **no plan is cheaper than `x` by more than `gap`**.
* `Cert.VerifiedLPOptimal.lower`: every plan costs at least `b ⬝ y`.

## Tags

certificate, JSON, linear programming, optimisation, duality
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LPOptimalLit where
  /-- Must be `"lp-optimal"`. -/
  kind : String
  /-- Constraint matrix (constraints × variables). -/
  A : Array (Array RatLit)
  /-- Right-hand sides. -/
  b : Array RatLit
  /-- Costs. -/
  c : Array RatLit
  /-- Plan. -/
  x : Array RatLit
  /-- Prices (dual solution). -/
  y : Array RatLit
  /-- Largest gap claimed. -/
  gap : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified optimal plan certificate. -/
structure VerifiedLPOptimal where
  /-- Constraints. -/
  m : Nat
  /-- Variables. -/
  n : Nat
  /-- Matrix. -/
  A : Fin m → Fin n → Rat
  /-- Right-hand sides. -/
  b : Fin m → Rat
  /-- Costs. -/
  c : Fin n → Rat
  /-- Plan. -/
  x : Fin n → Rat
  /-- Prices. -/
  y : Fin m → Rat
  /-- Gap. -/
  ε : Rat
  /-- **Proof** of the check. -/
  ok : LinearProgram.FeasibleQ A b x ∧ LinearProgram.DualFeasibleQ A c y ∧
    MatQ.dot c x - MatQ.dot b y ≤ ε

/-- Validate a raw `lp-optimal` certificate. -/
def verifyLPOptimal (c : LPOptimalLit) : Except String VerifiedLPOptimal := do
  unless c.kind = "lp-optimal" do throw s!"kind: expected \"lp-optimal\", got \"{c.kind}\""
  let m := c.b.size
  let n := c.c.size
  if m = 0 ∨ n = 0 then throw "b, c: no constraint or no variable given"
  checkMatrix "A" c.A m n
  checkVector "b" c.b m
  checkVector "c" c.c n
  checkVector "x" c.x n
  checkVector "y" c.y m
  checkVector "gap" #[c.gap] 1
  let A : Fin m → Fin n → Rat := fun i j => entry c.A i j
  let b : Fin m → Rat := fun i => vecEntry c.b i
  let cost : Fin n → Rat := fun j => vecEntry c.c j
  let x : Fin n → Rat := fun j => vecEntry c.x j
  let y : Fin m → Rat := fun i => vecEntry c.y i
  let ε := c.gap.toRat
  if h : LinearProgram.FeasibleQ A b x ∧ LinearProgram.DualFeasibleQ A cost y ∧
      MatQ.dot cost x - MatQ.dot b y ≤ ε then
    pure ⟨m, n, A, b, cost, x, y, ε, h⟩
  else
    for j in List.finRange n do
      unless decide (0 ≤ x j) do throw s!"x: variable {j.val + 1} is negative"
    for i in List.finRange m do
      unless decide (b i ≤ MatQ.mulVec A x i) do
        throw s!"constraint {i.val + 1} is not met: {showDec (MatQ.mulVec A x i) 6} < {
          showDec (b i) 6}"
      unless decide (0 ≤ y i) do throw s!"y: price {i.val + 1} is negative"
    for j in List.finRange n do
      unless decide (MatQ.mulVec (MatQ.transpose A) y j ≤ cost j) do
        throw s!"y: the prices give variable {j.val + 1} the value {
          showDec (MatQ.mulVec (MatQ.transpose A) y j) 6
          }, above its cost {showDec (cost j) 6}"
    throw s!"the gap is {showDecUp (MatQ.dot cost x - MatQ.dot b y) 6}; at most {
      showDec ε 6} was claimed"

/-- `verifyLPOptimal` of a certificate's JSON value. -/
def verifyLPOptimalOfJson (j : Json) : Except String VerifiedLPOptimal := do
  let c ← fromJson? (α := LPOptimalLit) j
  verifyLPOptimal c

/-- Parse a JSON string and `verifyLPOptimal` it. -/
def verifyLPOptimalJson (s : String) : Except String VerifiedLPOptimal := do
  let j ← Json.parse s
  verifyLPOptimalOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreLinearProgram

open Englib.Run Englib.Cert

/-- Checks `lp-optimal` certificates. -/
def checkLpOptimal : KindCheck := .json fun j => do
  let V ← verifyLPOptimalOfJson j
  pure ("optimal-within-gap",
    s!"  (cost {showDec (MatQ.dot V.c V.x) 4}; ",
    ["the model A, b, c describes the real problem"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lp-optimal", check := checkLpOptimal }]

end Englib.Cert.Kinds.CoreLinearProgram

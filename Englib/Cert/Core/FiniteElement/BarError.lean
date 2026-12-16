/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Bar
public import Englib.Cert.Basic

/-!
# Certificates: the error of a finite element solution on a bar

```json
{ "kind": "bar-error",
  "a": {"num": 200, "den": 1}, "c": {"num": 0, "den": 1},
  "load": [ {"num": 5, "den": 1}, ... ],
  "nodes": [ {"num": 0, "den": 1}, ... ],
  "values": [ {"num": 0, "den": 1}, ... ],
  "tol": {"num": 1, "den": 1000} }
```

The model is `−a u'' + c u = load(x)` on `[0, L]`, with `u` fixed at both ends to the first and
last of `values`. `load` is a polynomial, lowest power first. `nodes` start at 0 and increase,
and `values` are the finite element program's values at the nodes (joined by straight lines).

The checker proves, with exact fractions, that **every** exact solution `u` differs from the
program's solution by at most `tol` at every point of the bar (`Englib.Core.FiniteElement.Bar`). It
builds a balanced flux itself and picks its free constant to make the bound smallest. It needs
nothing else from the program.

## Main definitions

* `Cert.BarErrorLit`, `Cert.VerifiedBarError`, `Cert.verifyBarErrorJson`.

## Main statements

* `Cert.VerifiedBarError.abs_err_le`: **every exact solution is within `tol` of the finite
  element solution, at every point of the bar**.

## Tags

certificate, JSON, finite elements, error bound, a posteriori, Prager–Synge, hypercircle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BarErrorLit where
  /-- Must be `"bar-error"`. -/
  kind : String
  /-- Coefficient of `−u''` (for example `E A`, or `k A`). -/
  a : RatLit
  /-- Coefficient of `u` (an elastic support, or heat loss; 0 if none). -/
  c : RatLit
  /-- The load, as polynomial coefficients, lowest power first. -/
  load : Array RatLit
  /-- Node positions, from 0, increasing. -/
  nodes : Array RatLit
  /-- Finite element values at the nodes. -/
  values : Array RatLit
  /-- The claimed bound on the error. -/
  tol : RatLit
  deriving FromJson, ToJson

/-- A bar with the free constant of its flux set to `s0`. -/
def barWith (a c : ℚ) (f : List ℚ) (x U : Array ℚ) (s0 : ℚ) : Hypercircle.Bar :=
  ⟨a, c, f, x.size - 1, fun i => x.getD i 0, fun i => U.getD i 0, s0⟩

/-- The free constant that makes `η²` smallest. `η²` is a quadratic in it, so three values fix
it; any choice gives a valid bound, this one gives the best. -/
def bestS0 (a c : ℚ) (f : List ℚ) (x U : Array ℚ) : ℚ :=
  let e := fun s => (barWith a c f x U s).eta2
  let e0 := e 0
  let qa := (e 1 + e (-1)) / 2 - e0
  let qb := (e 1 - e (-1)) / 2
  if 0 < qa then -qb / (2 * qa) else 0

/-- A square root of `q ≥ 0`, rounded up to 9 decimals (for messages only). -/
def barSqrtUp (q : ℚ) : ℚ := ((Nat.sqrt (q * 10 ^ 18).ceil.toNat + 1 : ℕ) : ℚ) / 10 ^ 9

/-- A checked certificate: a sound bar and a bound `tol` with `L η² / (2a) ≤ tol²`. -/
structure VerifiedBarError where
  /-- The bar, with the flux constant chosen by the checker. -/
  B : Hypercircle.Bar
  /-- The bound on the error. -/
  tol : ℚ
  /-- **Proof**: the data are sound. -/
  ok : B.ok = true
  /-- **Proof**: `tol > 0`. -/
  tol_pos : 0 < tol
  /-- **Proof**: `L η² / (2a) ≤ tol²`. -/
  bound : B.L * B.eta2 / (2 * B.a) ≤ tol ^ 2

/-- The smallest `tol` the check can prove, rounded up (for messages only). -/
def VerifiedBarError.tolMin (V : VerifiedBarError) : ℚ :=
  barSqrtUp (V.B.L * V.B.eta2 / (2 * V.B.a))

/-- **Every exact solution is within `tol` of the finite element solution**, at every point `y`
of every element `m`. Here `u` is any function with `u' = u1`, `u1' = u2` (continuous) on the
bar, satisfying the equation and the end values (`Hypercircle.Bar.Sol`). -/
theorem VerifiedBarError.abs_err_le (V : VerifiedBarError) {u u1 u2 : ℝ → ℝ}
    (hs : V.B.Sol u u1 u2) {m : ℕ} (hm : m < V.B.N) {y : ℝ} (hy1 : (V.B.x m : ℝ) ≤ y)
    (hy2 : y ≤ V.B.x (m + 1)) : |u y - Poly.ev (V.B.lin m) y| ≤ V.tol :=
  Hypercircle.Bar.abs_err_le hs (Hypercircle.Bar.facts V.ok) V.tol_pos V.bound hm hy1 hy2

/-- Validate a raw `bar-error` certificate. -/
def verifyBarError (c : BarErrorLit) : Except String VerifiedBarError := do
  unless c.kind = "bar-error" do throw s!"kind: expected \"bar-error\", got \"{c.kind}\""
  checkVector "a" #[c.a] 1
  checkVector "c" #[c.c] 1
  checkVector "tol" #[c.tol] 1
  checkVector "load" c.load c.load.size
  checkVector "nodes" c.nodes c.nodes.size
  checkVector "values" c.values c.nodes.size
  if c.nodes.size < 2 then throw "nodes: need at least two"
  let x := c.nodes.map RatLit.toRat
  let U := c.values.map RatLit.toRat
  let f := (c.load.map RatLit.toRat).toList
  let a := c.a.toRat
  let cc := c.c.toRat
  let tol := c.tol.toRat
  unless decide (0 < a) do throw "a: must be above 0"
  unless decide (0 ≤ cc) do throw "c: must be at least 0"
  unless decide (0 < tol) do throw "tol: must be above 0"
  let B := barWith a cc f x U (bestS0 a cc f x U)
  unless decide (B.x 0 = 0) do throw "nodes: the first must be 0"
  unless B.ok do throw "nodes: must increase"
  let need := B.L * B.eta2 / (2 * B.a)
  unless decide (need ≤ tol ^ 2) do
    throw s!"the error may exceed tol: the smallest tol that can be proved is about \
      {showDecUp (barSqrtUp need) 9}"
  if h : B.ok = true ∧ 0 < tol ∧ B.L * B.eta2 / (2 * B.a) ≤ tol ^ 2 then
    return ⟨B, tol, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyBarError` it. -/
def verifyBarErrorJson (s : String) : Except String VerifiedBarError := do
  let j ← Json.parse s
  let c ← fromJson? (α := BarErrorLit) j
  verifyBarError c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreBarError

open Englib.Run Englib.Cert

/-- Checks `bar-error` certificates. -/
def checkBarError : KindCheck := .simple fun contents => do
  let V ← verifyBarErrorJson contents
  pure ("error-bounded",
    s!"  (every exact solution is within {showDecUp V.tol 9} of the finite element solution, \
      at every point of the bar, {V.B.N} elements; the smallest bound this check can prove \
      is about {showDecUp V.tolMin 9}); ",
    ["the equation -a u'' + c u = load, its constants and its end values are the right model",
      "the exact solution is smooth (twice differentiable, with a continuous second \
        derivative)",
      "the bound is for this model only, not for modelling errors"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bar-error", check := checkBarError }]

end Englib.Cert.Kinds.CoreBarError

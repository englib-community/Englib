/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Linear.VerifiedSolve.Defs

/-!
# Linear system certificates (JSON)

A `linear-system` certificate gives a linear model `K u = f` (a finite element model, a circuit,
a heat network) and the answer `v` of a solver working in floating point. The checker proves how
far `v` can be from the exact solution, and that every entry stays within its limit.

```json
{ "kind": "linear-system", "K": [[]], "f": [], "v": [], "R": [[]], "limit": [] }
```

`R` (optional) is a matrix close to the inverse of `K`; without it the checker uses the inverse of
the diagonal of `K`, which is enough for diagonally dominant models. `limit` (optional) is the
largest value allowed for each `|uᵢ|` (for example the largest displacement).

The checker computes, with exact fractions, the residual `f − K v`, the largest row sum `q` of
`|1 − R K|` and the largest entry `ρ` of `|R (f − K v)|`. It needs `q < 1`.

## Main definitions

* `Cert.LinearSystemLit`, `Cert.VerifiedLinearSystem`, `Cert.verifyLinearSystemJson`.

## Main statements

* `Cert.VerifiedLinearSystem.exact`: **the exact solution exists, every entry is within
  `ρ / (1 − q)` of `v` and within its limit**.
* `Cert.VerifiedLinearSystem.near`: every solution of `K u = f` is within `ρ / (1 − q)` of `v`.

## Tags

certificate, JSON, linear system, finite elements, error bound, floating point
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LinearSystemLit where
  /-- Must be `"linear-system"`. -/
  kind : String
  /-- Matrix `K` (square). -/
  K : Array (Array RatLit)
  /-- Right-hand side `f`. -/
  f : Array RatLit
  /-- Answer `v` of the solver. -/
  v : Array RatLit
  /-- Matrix close to the inverse of `K` (optional). -/
  R : Option (Array (Array RatLit)) := none
  /-- Largest `|uᵢ|` allowed (optional). -/
  limit : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified linear system certificate. -/
structure VerifiedLinearSystem where
  /-- Number of unknowns. -/
  n : Nat
  /-- Matrix. -/
  K : Fin n → Fin n → Rat
  /-- Right-hand side. -/
  f : Fin n → Rat
  /-- Answer of the solver. -/
  v : Fin n → Rat
  /-- Approximate inverse. -/
  R : Fin n → Fin n → Rat
  /-- Largest row sum of `|1 − R K|`. -/
  q : Rat
  /-- Largest entry of `|R (f − K v)|`. -/
  ρ : Rat
  /-- Limits. -/
  lim : Fin n → Rat
  /-- **Proof** of the check. -/
  ok : VerifiedSolve.SolveOk K R f v q ρ lim

/-- Largest of a list of rationals, or 0 (to choose `q` and `ρ`; their check is separate). -/
def listMax (l : List Rat) : Rat := l.foldl max 0

/-- Validate a raw `linear-system` certificate. -/
def verifyLinearSystem (c : LinearSystemLit) : Except String VerifiedLinearSystem := do
  unless c.kind = "linear-system" do throw s!"kind: expected \"linear-system\", got \"{c.kind}\""
  let n := c.f.size
  if n = 0 then throw "f: no unknown given"
  checkMatrix "K" c.K n n
  checkVector "f" c.f n
  checkVector "v" c.v n
  let K : Fin n → Fin n → Rat := fun i j => entry c.K i j
  let f : Fin n → Rat := fun i => vecEntry c.f i
  let v : Fin n → Rat := fun i => vecEntry c.v i
  let R : Fin n → Fin n → Rat ← match c.R with
    | some r => do
      checkMatrix "R" r n n
      pure fun i j => entry r i j
    | none => do
      for i in List.finRange n do
        if K i i = 0 then throw s!"K: diagonal entry {i.val + 1} is zero; send a matrix R"
      pure (MatQ.diagonal fun i => (K i i)⁻¹)
  let G := MatQ.memo (MatQ.sub MatQ.one (MatQ.mul R K))
  let q := listMax ((List.finRange n).map fun i => MatQ.sum fun j => (G i j).abs)
  let r := VerifiedSolve.residualQ K R f v
  let ρ := listMax ((List.finRange n).map fun i => (r i).abs)
  unless decide (q < 1) do
    throw s!"R is not close enough to the inverse of K: a row of |1 − R K| adds up to {
      showDecUp q 4}; it must be below 1. Send a better R"
  let lim : Fin n → Rat ← match c.limit with
    | some l => do
      checkVector "limit" l n
      pure fun i => vecEntry l i
    | none => pure fun i => (v i).abs + ρ / (1 - q)
  if h : VerifiedSolve.SolveOk K R f v q ρ lim then
    pure ⟨n, K, f, v, R, q, ρ, lim, h⟩
  else
    for i in List.finRange n do
      unless decide ((v i).abs + ρ / (1 - q) ≤ lim i) do
        throw s!"entry {i.val + 1}: |v| plus the error bound is {
          showDecUp ((v i).abs + ρ / (1 - q)) 6}; the limit is {showDec (lim i) 6}"
    throw "the check failed"

/-- `verifyLinearSystem` of a certificate's JSON value. -/
def verifyLinearSystemOfJson (j : Json) : Except String VerifiedLinearSystem := do
  let c ← fromJson? (α := LinearSystemLit) j
  verifyLinearSystem c

/-- Parse a JSON string and `verifyLinearSystem` it. -/
def verifyLinearSystemJson (s : String) : Except String VerifiedLinearSystem := do
  let j ← Json.parse s
  verifyLinearSystemOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreLinearSystem

open Englib.Run Englib.Cert

/-- Checks `linear-system` certificates. -/
def checkLinearSystem : KindCheck := .json fun j => do
  let V ← verifyLinearSystemOfJson j
  pure ("error-bounded",
    s!"  ({V.n} unknowns, error at most {showDecUp (V.ρ / (1 - V.q)) 9}; ",
    ["the model K and f describe the real system"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "linear-system", check := checkLinearSystem }]

end Englib.Cert.Kinds.CoreLinearSystem

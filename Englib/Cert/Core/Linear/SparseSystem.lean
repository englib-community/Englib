/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Core.Linear.SparseSystemRead
public import Englib.Core.Linear.SparseSolve

/-!
# Sparse system certificates (JSON)

A `sparse-system` certificate gives a large sparse linear model `K u = f` (a finite element
model, a heat or flow network) whose matrix is symmetric positive definite, the answer `v` of a
solver in floating point, and a proof that `K` is stiff enough: a number `μ > 0` and the columns
of a rounded Cholesky factor `L` of `K − μ I`. The checker proves that the exact solution
exists and that every entry of it is within `|r| / μ` of `v` (`r = f − K v`), and within its
limit. The work grows with the size of the factor, not with `n²`.

```json
{ "kind": "sparse-system",
  "K": {"den": 1, "rows": [[0, 2, 1, -1], [0, -1, 1, 2]]},
  "f": {"den": 1, "num": [1, 1]},
  "v": {"den": 1000, "num": [1000, 1000]},
  "mu": {"num": 1, "den": 2},
  "factor": {"den": 1024, "cols": [[0, 1024, 1, -512], [1, 887]]},
  "limit": {"den": 10, "num": [11, 11]} }
```

The reading is in `Englib.Cert.Core.Linear.SparseSystemRead` (no Mathlib), so that the native
checker `englib-check-fast` runs the same check much faster.

## Main definitions

* `Cert.VerifiedSparseSystem`, `Cert.verifySparseSystemJson`.

## Main statements

* `Cert.VerifiedSparseSystem.exact`: **the exact solution exists, and every solution is within
  its limits and within `|r| / μ` of `v` in every entry**.

## Tags

certificate, JSON, sparse matrix, finite elements, Cholesky, error bound
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A checked certificate. -/
structure VerifiedSparseSystem where
  /-- The inputs read from the certificate. -/
  I : SparseInput
  /-- **Proof**: the check. -/
  ok : SparseSolve.solveOk I.K I.dK I.cK I.m I.cL I.L I.f I.v I.lim = true

/-- The stiffness `μ` proved for `K`. -/
def VerifiedSparseSystem.μ (V : VerifiedSparseSystem) : ℚ :=
  SparseSolve.stiffness V.I.dK V.I.cK V.I.m

/-- **The exact solution exists; every solution `u` of `K u = f` (with `K` the rows over their
denominator) is within its limits (`|uᵢ| ≤ limᵢ`) and within `|r| / μ` of `v` in every entry
(stated squared: `μ² (uᵢ − vᵢ)² ≤ |r|²`).** -/
theorem VerifiedSparseSystem.exact (V : VerifiedSparseSystem) :
    (∃ u, SparseSolve.Solves V.I.K V.I.dK V.I.f u) ∧
      ∀ u, SparseSolve.Solves V.I.K V.I.dK V.I.f u → ∀ i < V.I.K.size,
        V.μ * V.μ * ((u i - V.I.v i) * (u i - V.I.v i)) ≤
          SparseSolve.sqn V.I.K.size (SparseSolve.resid V.I.K V.I.dK V.I.f V.I.v) ∧
        |u i| ≤ V.I.lim i :=
  SparseSolve.solveOk_sound V.ok

/-- Validate a raw `sparse-system` certificate. -/
def verifySparseSystem (c : SparseSystemLit) : Except String VerifiedSparseSystem := do
  let I ← readSparseSystem c
  if h : SparseSolve.solveOk I.K I.dK I.cK I.m I.cL I.L I.f I.v I.lim = true then
    pure ⟨I, h⟩
  else
    throw (sparseFailure I)

/-- Validate a `sparse-system` certificate given as JSON text. -/
def verifySparseSystemJson (s : String) : Except String VerifiedSparseSystem := do
  let j ← Json.parse s
  verifySparseSystem (← fromJson? (α := SparseSystemLit) j)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreSparseSystem

open Englib.Run Englib.Cert

/-- Checks `sparse-system` certificates. -/
def checkSparseSystem : KindCheck := .simple fun contents => do
  let V ← verifySparseSystemJson contents
  pure ("error-bounded",
    s!"  ({V.I.K.size} unknowns, {V.I.nnzK} entries in K, {V.I.nnzL} in the factor; \
      stiffness at least {showDec V.μ 9}, error at most {showDecUp V.I.bound 9} in every \
      entry; ",
    ["the model K and f describe the real system"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sparse-system", check := checkSparseSystem }]

end Englib.Cert.Kinds.CoreSparseSystem

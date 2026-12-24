/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Nuclear.KEff.Defs

/-!
# Multiplication factor certificates (JSON)

A `k-eff-bounds` certificate gives the matrices of a discrete criticality
problem `F φ = k M φ`, an importance vector and a bracket of `k`:

```json
{ "kind": "k-eff-bounds", "loss": [[...]], "production": [[...]],
  "importance": [...], "lower": {...}, "upper": {...} }
```

## Main definitions

* `Cert.KEffLit`, `Cert.VerifiedKEff`, `Cert.verifyKEffJson`.

## Main statements

* `Cert.VerifiedKEff.mem_Icc`: every real non-negative mode has `k` in the bracket.

## Tags

certificate, k_eff, criticality, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Nuclear

/-- Raw (untrusted) multiplication factor certificate. -/
structure KEffLit where
  /-- Must be `"k-eff-bounds"`. -/
  kind : String
  /-- Loss matrix `M`. -/
  loss : Array (Array RatLit)
  /-- Fission production matrix `F`. -/
  production : Array (Array RatLit)
  /-- Importance vector `w`. -/
  importance : Array RatLit
  /-- Lower bound of `k`. -/
  lower : RatLit
  /-- Upper bound of `k`. -/
  upper : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified multiplication factor certificate. -/
structure VerifiedKEff where
  /-- Number of unknowns. -/
  n : Nat
  /-- Loss matrix. -/
  M : Fin n → Fin n → Rat
  /-- Production matrix. -/
  F : Fin n → Fin n → Rat
  /-- Importance. -/
  w : Fin n → Rat
  /-- Lower bound. -/
  lo : Rat
  /-- Upper bound. -/
  hi : Rat
  /-- **Proof** of the bracket. -/
  ok : ImportanceBoundQ M F w lo hi

/-- Validate a raw multiplication factor certificate. -/
def verifyKEff (c : KEffLit) : Except String VerifiedKEff := do
  unless c.kind = "k-eff-bounds" do
    throw s!"kind: expected \"k-eff-bounds\", got \"{c.kind}\""
  let n := c.loss.size
  if n = 0 then throw "loss: empty matrix"
  checkMatrix "loss" c.loss n n
  checkMatrix "production" c.production n n
  checkVector "importance" c.importance n
  checkVector "lower" #[c.lower] 1
  checkVector "upper" #[c.upper] 1
  let M : Fin n → Fin n → Rat := fun i j => entry c.loss i j
  let F : Fin n → Fin n → Rat := fun i j => entry c.production i j
  let w : Fin n → Rat := fun i => vecEntry c.importance i
  let lo := c.lower.toRat
  let hi := c.upper.toRat
  for j in List.finRange n do
    let m := weightedQ w M j
    let f := weightedQ w F j
    unless 0 < m do throw s!"unknown {j}: weighted loss {m} is not positive"
    unless lo * m ≤ f do throw s!"unknown {j}: lower bound {lo} not proved, ratio {f / m}"
    unless f ≤ hi * m do throw s!"unknown {j}: upper bound {hi} not proved, ratio {f / m}"
  if h : ImportanceBoundQ M F w lo hi then pure ⟨n, M, F, w, lo, hi, h⟩
  else throw "certificate invalid"

/-- `verifyKEff` of a certificate's JSON value. -/
def verifyKEffOfJson (j : Json) : Except String VerifiedKEff := do
  let c ← fromJson? (α := KEffLit) j
  verifyKEff c

/-- Parse a JSON string and `verifyKEff` it. -/
def verifyKEffJson (s : String) : Except String VerifiedKEff := do
  let j ← Json.parse s
  verifyKEffOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesNuclearKEff

open Englib.Run Englib.Cert

/-- Checks `k-eff-bounds` certificates. -/
def checkKEffBounds : KindCheck := .custom fun kind contents report => do
  match verifyKEffJson contents with
  | .ok V =>
    let verdict := if V.hi < 1 then "subcritical" else
      if 1 < V.lo then "supercritical" else "k-bounded"
    report true [("kind", kind), ("verdict", verdict), ("unknowns", V.n),
      ("lower", toString V.lo), ("upper", toString V.hi)]
      s!"  ({verdict}: {V.lo} ≤ k ≤ {V.hi} for the discrete model; unknowns = {V.n})"
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "k-eff-bounds", check := checkKEffBounds }]

end Englib.Cert.Kinds.ResourcesNuclearKEff

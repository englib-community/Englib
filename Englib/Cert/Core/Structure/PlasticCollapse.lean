/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Structure.LimitAnalysis.Defs

/-!
# Plastic collapse certificates (JSON)

A `plastic-collapse` certificate claims that a ductile structure carries a load pattern `p` times a
required factor (for example 1.5), and brackets its collapse load factor. It gives:

* the equilibrium matrix `A` (one row per degree of freedom, one column per member), the member
  capacities `capacity` (the same in tension and compression) and the load pattern `p`;
* a static solution: member forces `s` in equilibrium with `factor × p`, each within capacity;
* a collapse mechanism: nodal velocities `v` with `p ⬝ v > 0`.

```json
{ "kind": "plastic-collapse", "A": [[]], "capacity": [], "p": [], "factor": {}, "s": [],
  "v": [], "required": {} }
```

The collapse factor lies between `factor` and the factor of the mechanism. Rigid, perfectly
plastic members; buckling and fracture must be checked separately.

## Main definitions

* `Cert.PlasticCollapseLit`, `Cert.VerifiedPlasticCollapse`, `Cert.verifyPlasticCollapseJson`.

## Main statements

* `Cert.VerifiedPlasticCollapse.carries`: **the required load factor is carried** (static).
* `Cert.VerifiedPlasticCollapse.bracket`: **no static load factor exceeds the factor of the
  mechanism**.

## Tags

certificate, JSON, plastic collapse, limit analysis, load factor
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PlasticCollapseLit where
  /-- Must be `"plastic-collapse"`. -/
  kind : String
  /-- Equilibrium matrix (degrees of freedom × members). -/
  A : Array (Array RatLit)
  /-- Capacity of each member. -/
  capacity : Array RatLit
  /-- Load pattern. -/
  p : Array RatLit
  /-- Static load factor. -/
  factor : RatLit
  /-- Member forces of the static solution. -/
  s : Array RatLit
  /-- Velocities of the mechanism. -/
  v : Array RatLit
  /-- Load factor required. -/
  required : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified plastic collapse certificate. -/
structure VerifiedPlasticCollapse where
  /-- Degrees of freedom. -/
  d : Nat
  /-- Members. -/
  m : Nat
  /-- Equilibrium matrix. -/
  A : Fin d → Fin m → Rat
  /-- Capacities. -/
  c : Fin m → Rat
  /-- Load pattern. -/
  p : Fin d → Rat
  /-- Static factor. -/
  μ : Rat
  /-- Member forces. -/
  s : Fin m → Rat
  /-- Mechanism. -/
  v : Fin d → Rat
  /-- Required factor. -/
  req : Rat
  /-- **Proof** of the check. -/
  ok : LimitAnalysis.StaticQ A c p μ s ∧ (∀ k, 0 ≤ c k) ∧ 0 ≤ req ∧ req ≤ μ ∧ 0 < MatQ.dot p v

/-- The factor of the mechanism (an upper bound of the collapse factor). -/
def VerifiedPlasticCollapse.upper (V : VerifiedPlasticCollapse) : Rat :=
  LimitAnalysis.dissipationQ V.A V.c V.v / MatQ.dot V.p V.v

/-- Validate a raw `plastic-collapse` certificate. -/
def verifyPlasticCollapse (c : PlasticCollapseLit) : Except String VerifiedPlasticCollapse := do
  unless c.kind = "plastic-collapse" do
    throw s!"kind: expected \"plastic-collapse\", got \"{c.kind}\""
  let d := c.p.size
  let m := c.capacity.size
  if d = 0 ∨ m = 0 then throw "p, capacity: no degree of freedom or no member given"
  checkMatrix "A" c.A d m
  checkVector "capacity" c.capacity m
  checkVector "p" c.p d
  checkVector "s" c.s m
  checkVector "v" c.v d
  checkVector "data" #[c.factor, c.required] 2
  let A : Fin d → Fin m → Rat := fun i k => entry c.A i k
  let cap : Fin m → Rat := fun k => vecEntry c.capacity k
  let p : Fin d → Rat := fun i => vecEntry c.p i
  let s : Fin m → Rat := fun k => vecEntry c.s k
  let v : Fin d → Rat := fun i => vecEntry c.v i
  let μ := c.factor.toRat
  let req := c.required.toRat
  if h : LimitAnalysis.StaticQ A cap p μ s ∧ (∀ k, 0 ≤ cap k) ∧ 0 ≤ req ∧ req ≤ μ ∧
      0 < MatQ.dot p v then
    pure ⟨d, m, A, cap, p, μ, s, v, req, h⟩
  else
    for k in List.finRange m do
      unless decide (0 ≤ cap k) do throw s!"member {k.val + 1}: capacity must not be negative"
      unless decide ((s k).abs ≤ cap k) do
        throw s!"member {k.val + 1}: force {showDec (s k) 3} is beyond its capacity {
          showDec (cap k) 3}"
    for i in List.finRange d do
      unless decide (MatQ.mulVec A s i = μ * p i) do
        throw s!"degree of freedom {i.val + 1}: the member forces give {
          showDec (MatQ.mulVec A s i) 6
          }, the load is {showDec (μ * p i) 6}: not in equilibrium"
    unless decide (0 < MatQ.dot p v) do throw "v: the load must do positive work on the mechanism"
    unless decide (0 ≤ req) do throw "required: must not be negative"
    throw s!"the static factor {showDec μ 4} is below the required {showDec req 4}"

/-- `verifyPlasticCollapse` of a certificate's JSON value. -/
def verifyPlasticCollapseOfJson (j : Json) : Except String VerifiedPlasticCollapse := do
  let c ← fromJson? (α := PlasticCollapseLit) j
  verifyPlasticCollapse c

/-- Parse a JSON string and `verifyPlasticCollapse` it. -/
def verifyPlasticCollapseJson (s : String) : Except String VerifiedPlasticCollapse := do
  let j ← Json.parse s
  verifyPlasticCollapseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CorePlasticCollapse

open Englib.Run Englib.Cert

/-- Checks `plastic-collapse` certificates. -/
def checkPlasticCollapse : KindCheck := .json fun j => do
  let V ← verifyPlasticCollapseOfJson j
  pure ("carries-required",
    s!"  (collapse factor between {showDec V.μ 4} and {showDecUp V.upper 4}; ",
    ["capacities of the members", "ductility of the members", "separate buckling checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "plastic-collapse", check := checkPlasticCollapse }]

end Englib.Cert.Kinds.CorePlasticCollapse

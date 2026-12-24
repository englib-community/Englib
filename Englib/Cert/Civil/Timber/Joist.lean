/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Timber.Joist.Defs

/-!
# Joist certificates (JSON)

A `joists` certificate claims that each simply supported joist of a list bends less than its limit
`span / ratio` under a uniform load (for example `ratio = 300`).

```json
{ "kind": "joists", "load": [], "span": [], "modulus": [], "inertia": [], "ratio": [] }
```

Units: N/m, m, Pa, m⁴; `ratio` has no unit. One entry per joist. Only the bending of a simple
beam is checked: not strength, shear, creep, vibration or the supports.

## Main definitions

* `Cert.JoistsLit`, `Cert.VerifiedJoists`, `Cert.verifyJoistsJson`.

## Main statements

* `Cert.VerifiedJoists.within` (in `Englib.Cert.Civil.Timber.Joist.Meaning`): **each joist bends
  less than its limit**, also under any smaller
  load.
* `Cert.VerifiedJoists.span_ok` (in `Englib.Cert.Civil.Timber.Joist.Meaning`): the cube of each span
  is at most the largest one allowed.

## Tags

certificate, JSON, timber, joist, deflection
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure JoistsLit where
  /-- Must be `"joists"`. -/
  kind : String
  /-- Uniform load on each joist (N/m). -/
  load : Array RatLit
  /-- Span of each joist (m). -/
  span : Array RatLit
  /-- Elastic modulus (Pa). -/
  modulus : Array RatLit
  /-- Second moment of area (m⁴). -/
  inertia : Array RatLit
  /-- The limit is `span / ratio`. -/
  ratio : Array RatLit
  deriving FromJson, ToJson, Repr

/-- The check of one joist. -/
def JoistOk (w L E I n : Rat) : Prop :=
  0 < w ∧ 0 < L ∧ 0 < E ∧ 0 < I ∧ 0 < n ∧ Joist.deflectionQ w L E I ≤ L / n

instance (w L E I n : Rat) : Decidable (JoistOk w L E I n) := by unfold JoistOk; infer_instance

/-- A verified joists certificate. -/
structure VerifiedJoists where
  /-- Number of joists. -/
  k : Nat
  /-- Loads. -/
  w : Fin k → Rat
  /-- Spans. -/
  L : Fin k → Rat
  /-- Moduli. -/
  E : Fin k → Rat
  /-- Second moments of area. -/
  I : Fin k → Rat
  /-- Ratios. -/
  n : Fin k → Rat
  /-- **Proof** of the check. -/
  ok : ∀ i, JoistOk (w i) (L i) (E i) (I i) (n i)

/-- Validate a raw `joists` certificate. -/
def verifyJoists (c : JoistsLit) : Except String VerifiedJoists := do
  unless c.kind = "joists" do throw s!"kind: expected \"joists\", got \"{c.kind}\""
  let k := c.span.size
  if k = 0 then throw "span: no joist given"
  checkVector "load" c.load k
  checkVector "span" c.span k
  checkVector "modulus" c.modulus k
  checkVector "inertia" c.inertia k
  checkVector "ratio" c.ratio k
  let w : Fin k → Rat := fun i => vecEntry c.load i
  let L : Fin k → Rat := fun i => vecEntry c.span i
  let E : Fin k → Rat := fun i => vecEntry c.modulus i
  let I : Fin k → Rat := fun i => vecEntry c.inertia i
  let n : Fin k → Rat := fun i => vecEntry c.ratio i
  if h : ∀ i, JoistOk (w i) (L i) (E i) (I i) (n i) then pure ⟨k, w, L, E, I, n, h⟩
  else
    for i in List.finRange k do
      unless decide (0 < w i ∧ 0 < L i ∧ 0 < E i ∧ 0 < I i ∧ 0 < n i) do
        throw s!"joist {i.val + 1}: every value must be positive"
      let d := Joist.deflectionQ (w i) (L i) (E i) (I i)
      unless decide (d ≤ L i / n i) do
        throw s!"joist {i.val + 1}: it bends {showDec (1000 * d) 1} mm, more than the limit of \
          {showDec (1000 * (L i / n i)) 1} mm"
    throw "a joist fails the check"

/-- `verifyJoists` of a certificate's JSON value. -/
def verifyJoistsOfJson (j : Json) : Except String VerifiedJoists := do
  let c ← fromJson? (α := JoistsLit) j
  verifyJoists c

/-- Parse a JSON string and `verifyJoists` it. -/
def verifyJoistsJson (s : String) : Except String VerifiedJoists := do
  let j ← Json.parse s
  verifyJoistsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilTimberJoist

open Englib.Run Englib.Cert

/-- Checks `joists` certificates. -/
def checkJoists : KindCheck := .json fun j => do
  let V ← verifyJoistsOfJson j
  pure ("within-limit",
    s!"  ({V.k} joists; ",
    ["loads", "modulus of the timber grade", "sections"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "joists", check := checkJoists }]

end Englib.Cert.Kinds.CivilTimberJoist

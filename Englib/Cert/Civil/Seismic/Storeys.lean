/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Seismic.Storeys

/-!
# Storey certificates (JSON)

A `storeys` certificate claims that a building pushed sideways is strong and stiff enough.

```json
{ "kind": "storeys", "force": {}, "stiffness": {}, "strength": {}, "drift": {} }
```

## Main definitions

* `Cert.StoreysLit`, `Cert.VerifiedStoreys`, `Cert.verifyStoreysJson`.

## Main statements

* `Cert.VerifiedStoreys.storey`: what is proved.

## Implementation notes

The side forces are given: **no seismic standard is checked**.

## Tags

certificate, JSON, storey, drift
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StoreysLit where
  /-- Must be `"storeys"`. -/
  kind : String
  /-- Side force on each floor, lowest first. -/
  force : Array RatLit
  /-- Side stiffness of each storey. -/
  stiffness : Array RatLit
  /-- Side strength of each storey. -/
  strength : Array RatLit
  /-- Largest allowed drift of each storey. -/
  drift : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified storeys certificate. -/
structure VerifiedStoreys where
  /-- The data. -/
  data : Seismic.Building
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **No storey is overloaded nor drifts too much.** -/
theorem VerifiedStoreys.storey (V : VerifiedStoreys) {f d : ℕ → ℝ}
    (hf : Seismic.Balanced V.data.floors (fun i => (V.data.force i : ℝ)) f)
    (hd : ∀ i < V.data.floors, f i = V.data.stiffness i * d i) {i : ℕ} (hi : i < V.data.floors) :
    |f i| ≤ V.data.strength i ∧ |d i| ≤ V.data.drift i := Seismic.Building.ok V.ok hf hd hi

/-- The room left in a building that passes: the storey that uses the largest share of its
strength, and the one whose drift uses the largest share of its limit. -/
def storeysAdvice (b : Seismic.Building) : String :=
  let shares := (List.range b.floors).map fun i =>
    (i, (if b.strength i = 0 then 0 else |b.shear i| / b.strength i),
      (if b.stiffness i * b.drift i = 0 then 0 else |b.shear i| / (b.stiffness i * b.drift i)))
  let top (key : ℕ × ℚ × ℚ → ℚ) := shares.foldl (fun a x => if key a < key x then x else a)
    (0, 0, 0)
  let (i, s, _) := top (·.2.1)
  let (j, _, d) := top (·.2.2)
  let pct (q : ℚ) := showShort (roundSig (q * 100) true)
  s!"storey {i} uses the most of its strength ({pct s}%); storey {j} has the largest drift \
    ({pct d}% of its limit)"

/-- Validate a raw `storeys` certificate. -/
def verifyStoreys (c : StoreysLit) : Except String VerifiedStoreys := do
  unless c.kind = "storeys" do throw s!"kind: expected \"storeys\", got \"{c.kind}\""
  let n := c.force.size
  if n = 0 then throw "force: no floor given"
  checkVector "force" c.force n
  checkVector "stiffness" c.stiffness n
  checkVector "strength" c.strength n
  checkVector "drift" c.drift n
  let b : Seismic.Building := ⟨n, vecEntry c.force, vecEntry c.stiffness, vecEntry c.strength,
    vecEntry c.drift⟩
  if h : b.Check then pure ⟨b, h⟩
  else
    for i in [0:n] do
      if b.stiffness i ≤ 0 then throw s!"storey {i}: the stiffness is not positive"
      if b.strength i < |b.shear i| then
        throw s!"storey {i}: the force {showShort |b.shear i|} is more than the strength \
          {showShort (b.strength i)}{beyondText |b.shear i| (b.strength i)}. Fix: a strength \
          of at least {showShort |b.shear i|}"
      if b.stiffness i * b.drift i < |b.shear i| then
        let d := |b.shear i| / b.stiffness i
        throw s!"storey {i}: the drift is {showShort d}, more than {showShort (b.drift i)}\
          {beyondText d (b.drift i)}. Fix: a stiffness of at least \
          {showShort (|b.shear i| / b.drift i)} (now {showShort (b.stiffness i)})"
    throw "refused"

/-- Parse a JSON string and `verifyStoreys` it. -/
def verifyStoreysJson (s : String) : Except String VerifiedStoreys := do
  let j ← Json.parse s
  let c ← fromJson? (α := StoreysLit) j
  verifyStoreys c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilSeismicStoreys

open Englib.Run Englib.Cert

/-- Checks `storeys` certificates. -/
def checkStoreys : KindCheck := .custom fun kind contents report => do
  match verifyStoreysJson contents with
  | .ok V =>
    let evidence := ["side forces from a standard", "stiffness and strength"]
    report true [("kind", kind), ("verdict", "storeys-ok"), ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.data.floors} floors; {storeysAdvice V.data}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "storeys", check := checkStoreys }]

end Englib.Cert.Kinds.CivilSeismicStoreys

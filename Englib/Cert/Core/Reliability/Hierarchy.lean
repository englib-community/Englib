/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Reliability.Hierarchy.Defs
public import Std.Data.HashMap

/-!
# Capacity design (JSON)

A `capacity-design` certificate: the fuses (parts chosen to give way first, each with its
strength, its strength the other way and its overstrength factor) and the protected parts (each
with a demand linear in the fuse forces, plus other actions, and its strengths). The claim: every
protected part holds whatever the fuses carry, up to their overstrength.

```json
{ "kind": "capacity-design",
  "overstrength": {},
  "fuses": [{"name": "beam 1 left", "strength": {}, "reverse": {}, "overstrength": {}}],
  "parts": [{"name": "beam 1 shear", "demand": [{"fuse": "beam 1 left", "factor": {}}],
             "other": {}, "strength": {}, "reverse": {}}] }
```

`reverse` (a strength the other way, as a magnitude) defaults to `strength`; a part with
`"oneSided": true` has no limit the other way (one side of an interaction domain); a fuse's
`overstrength` defaults to the certificate's; `other` defaults to 0. The terms of a demand list
their fuses in the order of `fuses`, each once.

## Main definitions

* `Cert.CapacityDesignLit`, `Cert.VerifiedCapacityDesign`, `Cert.verifyCapacityDesignJson`.

## Main statements

In `Englib.Cert.Core.Reliability.Hierarchy.Meaning`:

* `Cert.VerifiedCapacityDesign.within_parts`: **every protected part holds whatever the fuses
  carry, up to their overstrength.**
* `Cert.VerifiedCapacityDesign.fuses_reach`: the fuses can all reach their strength first.
* `Hierarchy.Design.exists_fails` (in `Englib.Core.Reliability.Hierarchy`): a refused part
  really fails for some fuse forces within the overstrength.

## Implementation notes

Linear in the number of fuses, parts and terms.

## Tags

certificate, capacity design, overstrength, strength hierarchy, ductility, JSON
-/

@[expose] public section

open Englib.Run Englib.Hierarchy

namespace Englib.Cert

/-- A fuse (raw). -/
structure CDFuseLit where
  /-- Name. -/
  name : String
  /-- Strength (`≥ 0`). -/
  strength : RatLit
  /-- Strength the other way, as a magnitude (default: `strength`). -/
  reverse : Option RatLit := none
  /-- Overstrength factor (default: the certificate's). -/
  overstrength : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- One term of a demand (raw): `factor` times the force of the fuse `fuse`. -/
structure CDTermLit where
  /-- Name of the fuse. -/
  fuse : String
  /-- Demand per unit force of the fuse. -/
  factor : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A protected part (raw). -/
structure CDPartLit where
  /-- Name. -/
  name : String
  /-- The terms of its demand. -/
  demand : Array CDTermLit
  /-- Demand from other actions (default 0). -/
  other : Option RatLit := none
  /-- Strength. -/
  strength : RatLit
  /-- Strength the other way, as a magnitude (default: `strength`). -/
  reverse : Option RatLit := none
  /-- No limit the other way (one side of an interaction domain); default false. -/
  oneSided : Option Bool := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `capacity-design` certificate. -/
structure CapacityDesignLit where
  /-- Must be `"capacity-design"`. -/
  kind : String
  /-- Overstrength factor of the fuses (`≥ 1`). -/
  overstrength : RatLit
  /-- The fuses. -/
  fuses : Array CDFuseLit
  /-- The protected parts. -/
  parts : Array CDPartLit
  deriving FromJson, ToJson, Repr

/-- A verified `capacity-design` certificate. -/
structure VerifiedCapacityDesign where
  /-- Number of fuses. -/
  f : Nat
  /-- The design. -/
  D : Design f
  /-- Names of the parts, in order (for messages). -/
  partNames : Array String
  /-- **Proof** of the check. -/
  ok : D.okB = true

/-- Validate a raw `capacity-design` certificate. -/
def verifyCapacityDesign (c : CapacityDesignLit) : Except String VerifiedCapacityDesign := do
  unless c.kind = "capacity-design" do
    throw s!"kind: expected \"capacity-design\", got \"{c.kind}\""
  checkVector "overstrength" #[c.overstrength] 1
  let f := c.fuses.size
  let mut idx : Std.HashMap String Nat := {}
  for u in c.fuses, k in [0:f] do
    if idx.contains u.name then throw s!"fuses[{k}]: the name \"{u.name}\" is used twice"
    idx := idx.insert u.name k
    checkVector s!"fuses[{k}]" (#[u.strength] ++ u.reverse.toArray ++ u.overstrength.toArray)
      (1 + u.reverse.toArray.size + u.overstrength.toArray.size)
  let γ := c.overstrength.toRat
  let fuseAt (k : Nat) : Fuse :=
    let u := c.fuses.getD k default
    { lo := -(u.reverse.getD u.strength).toRat, hi := u.strength.toRat,
      over := (u.overstrength.map RatLit.toRat).getD γ }
  let mut parts : Array (Part f) := #[]
  for P in c.parts, p in [0:c.parts.size] do
    checkVector s!"parts[{p}]" (#[P.strength] ++ P.reverse.toArray ++ P.other.toArray)
      (1 + P.reverse.toArray.size + P.other.toArray.size)
    let mut terms : Array (Fin f × Rat) := #[]
    for t in P.demand, q in [0:P.demand.size] do
      checkVector s!"parts[{p}].demand[{q}].factor" #[t.factor] 1
      match idx.get? t.fuse with
      | some k =>
        if h : k < f then terms := terms.push (⟨k, h⟩, t.factor.toRat)
        else throw s!"parts[{p}].demand[{q}]: no fuse \"{t.fuse}\""
      | none => throw s!"parts[{p}].demand[{q}]: no fuse \"{t.fuse}\""
    parts := parts.push
      { terms := terms.toList, other := (P.other.map RatLit.toRat).getD 0,
        lo := if P.oneSided.getD false then none else some (-(P.reverse.getD P.strength).toRat)
        hi := P.strength.toRat }
  let D : Design f := { fuses := fun k => fuseAt k.val, parts := parts.toList }
  let partNames := c.parts.map (·.name)
  if h : D.okB = true then pure ⟨f, D, partNames, h⟩
  else
    -- why not
    for k in List.finRange f do
      let u := D.fuses k
      let w := s!"fuses[{k.val}] ({(c.fuses.getD k.val default).name})"
      unless decide (0 ≤ u.hi) do throw s!"{w}: the strength must be ≥ 0"
      unless decide (u.lo ≤ 0) do throw s!"{w}: the reverse strength must be ≥ 0"
      unless decide (1 ≤ u.over) do
        throw s!"{w}: the overstrength factor {showShort u.over} must be ≥ 1"
    for P in parts, p in [0:parts.size] do
      let w := s!"parts[{p}] ({partNames.getD p ""})"
      unless increasingB P.terms do
        throw s!"{w}: list the fuses of the demand in the order of `fuses`, each once (add \
          the factors of a fuse listed twice)"
      let up := D.upper P
      unless decide (up ≤ P.hi) do
        throw s!"{w}: with the fuses at their overstrength, the demand can reach \
          {showShort up}, above its strength {showShort P.hi}{beyondText up P.hi}: it could \
          fail before the fuses"
      let lw := D.lower P
      if let some lo := P.lo then
        unless decide (lo ≤ lw) do
          throw s!"{w}: with the fuses at their overstrength, the demand can reach \
            {showShort lw} the other way, beyond its strength {showShort lo}\
            {beyondText lw lo}: it could fail before the fuses"
    throw "the design does not pass"

/-- Parse a JSON string and `verifyCapacityDesign` it. -/
def verifyCapacityDesignJson (s : String) : Except String VerifiedCapacityDesign := do
  let j ← Json.parse s
  let c ← fromJson? (α := CapacityDesignLit) j
  verifyCapacityDesign c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreReliabilityHierarchy

open Englib.Run Englib.Cert

/-- Checks `capacity-design` certificates. -/
def checkCapacityDesign : KindCheck := .simple fun contents => do
  let V ← verifyCapacityDesignJson contents
  pure ("holds",
    s!"  (each of the {V.D.parts.length} protected parts holds whatever the {V.f} fuses carry \
      up to their overstrength, so the fuses can all reach their strength first; ",
    ["the free bodies: each part's demand as a linear function of the fuse forces (equilibrium \
       or the code's formula)",
      "the overstrength factors and resistance factors: the code's (cite issuer, edition and \
       clause), covering the real strength of the fuses (evidence)",
      "that the real system forms the intended mechanism (higher modes, hardening, dynamics): \
       not proved"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "capacity-design", check := checkCapacityDesign }]

end Englib.Cert.Kinds.CoreReliabilityHierarchy

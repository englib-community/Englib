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

With `"constraints"` (`[{"name", "terms", "lower", "upper"}]`, linear in the fuse forces, either
limit optional), the parts are checked over the fuse forces within the overstrength that satisfy
every constraint, each from its `"multipliers"` (`{"upper": [{"constraint", "multiplier"}],
"lower": [...]}`): any multipliers give a valid bound, those of an optimal dual solution of the
linear program of the part's largest (smallest) demand give the best one.

## Main definitions

* `Cert.CapacityDesignLit`, `Cert.VerifiedCapacityDesign`, `Cert.verifyCapacityDesignJson`.

## Main statements

In `Englib.Cert.Core.Reliability.Hierarchy.Meaning`:

* `Cert.VerifiedCapacityDesign.within_parts`: **every protected part holds whatever the fuses
  carry, up to their overstrength.**
* `Cert.VerifiedCapacityDesign.fuses_reach`: the fuses can all reach their strength first.
* `Cert.VerifiedCapacityDesign.constrained_parts`: with `constraints`, every protected part
  holds over the fuse forces within the overstrength that satisfy them all, from each part's
  multipliers.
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

/-- A multiplier of a constraint (raw): the name of a constraint and the multiplier. -/
structure CDMultLit where
  /-- Name of the constraint. -/
  constraint : String
  /-- The multiplier (any sign). -/
  multiplier : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- The multipliers of a part (raw): those bounding its demand from above and from below (each
default none: the fuses' ranges alone). -/
structure CDMultsLit where
  /-- Multipliers bounding the demand from above. -/
  upper : Option (Array CDMultLit) := none
  /-- Multipliers bounding the demand from below. -/
  lower : Option (Array CDMultLit) := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A linear constraint on the fuse forces (raw): `lower ≤ ∑ factor · force ≤ upper`, either
limit optional (at least one given). -/
structure CDConstraintLit where
  /-- Name. -/
  name : String
  /-- Its terms (fuses in the order of `fuses`, each once; with `constraintMatrix`, leave it
  out). -/
  terms : Option (Array CDTermLit) := none
  /-- Lower limit (default none). -/
  lower : Option RatLit := none
  /-- Upper limit (default none). -/
  upper : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A protected part (raw). -/
structure CDPartLit where
  /-- Name. -/
  name : String
  /-- The terms of its demand (default none; with `demandMatrix`, leave it out). -/
  demand : Option (Array CDTermLit) := none
  /-- Demand from other actions (default 0). -/
  other : Option RatLit := none
  /-- Strength. -/
  strength : RatLit
  /-- Strength the other way, as a magnitude (default: `strength`). -/
  reverse : Option RatLit := none
  /-- No limit the other way (one side of an interaction domain); default false. -/
  oneSided : Option Bool := none
  /-- Multipliers of the constraints (with `constraints`; default none). -/
  multipliers : Option CDMultsLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A fuse of an amplified group (raw): the name of a fuse, the design force on it and the part
of that force from other actions (default 0). -/
structure CDAmpFuseLit where
  /-- Name of the fuse. -/
  fuse : String
  /-- Design force `F`. -/
  force : RatLit
  /-- Part `F0` of the force from other actions (default 0). -/
  offset : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A part protected by an amplified group (raw): the name of a part (its strengths), the demand
from other actions and the demand that the factor amplifies. -/
structure CDAmpPartLit where
  /-- Name of the part. -/
  part : String
  /-- Demand `D0` from other actions. -/
  base : RatLit
  /-- Demand `D1` that the factor amplifies. -/
  load : RatLit
  /-- The part's own factor (default: the group's). -/
  factor : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- An amplified group (raw). -/
structure CDAmpLit where
  /-- Name of the group (for messages). -/
  name : String
  /-- Factor `k` applied to `Ω`. -/
  factor : RatLit
  /-- Whether each fuse's resistance includes its overstrength factor (default false). -/
  overstrength : Option Bool := none
  /-- Lower limit of `Ω` (default none). -/
  omegaMin : Option RatLit := none
  /-- Upper limit of the amplification (default none). -/
  cap : Option RatLit := none
  /-- The fuses of the group. -/
  fuses : Array CDAmpFuseLit
  /-- The parts it protects. -/
  parts : Array CDAmpPartLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- The multipliers of every part as matrices (raw): row `p` holds the multipliers of part `p`,
column `j` those of constraint `j` (`0`: none). -/
structure CDMultMatrixLit where
  /-- Multipliers bounding the demands from above (default none). -/
  upper : Option (Array (Array RatLit)) := none
  /-- Multipliers bounding the demands from below (default none). -/
  lower : Option (Array (Array RatLit)) := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A state of the fuses (raw): a name and the force of each fuse (an object
`{fuse name: force}`; a fuse left out carries 0). -/
structure CDStateLit where
  /-- Name of the state (for messages). -/
  name : String
  /-- The forces, by fuse name. -/
  forces : Json
  deriving FromJson, ToJson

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
  /-- Groups whose parts are checked with demands amplified by `Ω` (optional). -/
  amplified : Option (Array CDAmpLit) := none
  /-- States of the fuses at which the parts are checked, in place of every combination within
  the overstrength (optional). -/
  states : Option (Array CDStateLit) := none
  /-- Linear constraints on the fuse forces: the parts are checked over the forces within the
  overstrength that satisfy them all (optional; not with `states`). -/
  constraints : Option (Array CDConstraintLit) := none
  /-- The demands as a matrix (optional, in place of each part's `demand`): row `p` for part
  `p`, column `k` the factor of fuse `k` (`0`: no term). -/
  demandMatrix : Option (Array (Array RatLit)) := none
  /-- The terms of the constraints as a matrix (optional, in place of each constraint's
  `terms`): row `j` for constraint `j`, column `k` the factor of fuse `k`. -/
  constraintMatrix : Option (Array (Array RatLit)) := none
  /-- The multipliers of the parts as matrices (optional, in place of each part's
  `multipliers`). -/
  multiplierMatrix : Option CDMultMatrixLit := none
  deriving FromJson, ToJson

/-- The terms of row `w` of a matrix over the fuses `names`: one term per entry other than `0`. -/
def cdRowTerms (names : Array String) (w : String) (row : Array RatLit) :
    Except String (Array CDTermLit) := do
  unless row.size = names.size do
    throw s!"{w}: {row.size} entries, expected {names.size} (one per fuse)"
  checkVector w row names.size
  pure <| (row.zip names).filterMap fun (a, n) =>
    if a.toRat = 0 then none else some { fuse := n, factor := a }

/-- The multipliers of row `w` of a matrix over the constraints `names`: one per entry other than
`0`. -/
def cdRowMults (names : Array String) (w : String) (row : Array RatLit) :
    Except String (Array CDMultLit) := do
  unless row.size = names.size do
    throw s!"{w}: {row.size} entries, expected {names.size} (one per constraint)"
  checkVector w row names.size
  pure <| (row.zip names).filterMap fun (a, n) =>
    if a.toRat = 0 then none else some { constraint := n, multiplier := a }

/-- The certificate with its matrices (`demandMatrix`, `constraintMatrix`, `multiplierMatrix`)
written as the terms and multipliers of each part and constraint: the columnar form of large
certificates (whose matrices can be in array files) read as the usual one. -/
def cdColumns (c : CapacityDesignLit) : Except String CapacityDesignLit := do
  let fuses := c.fuses.map (·.name)
  let rows (w : String) (M : Array (Array RatLit)) (n : Nat) : Except String Unit := do
    unless M.size = n do throw s!"{w}: {M.size} rows, expected {n}"
  let mut parts := c.parts
  if let some M := c.demandMatrix then
    rows "demandMatrix" M parts.size
    for i in [0:parts.size] do
      let P := parts[i]!
      if P.demand.isSome then
        throw s!"parts[{i}] ({P.name}): give its demand in `demand` or in `demandMatrix`, \
          not both"
      parts := parts.set! i { P with demand := some (← cdRowTerms fuses
        s!"demandMatrix[{i}]" M[i]!) }
  let mut cons := c.constraints.getD #[]
  if let some M := c.constraintMatrix then
    rows "constraintMatrix" M cons.size
    for j in [0:cons.size] do
      let C := cons[j]!
      if C.terms.isSome then
        throw s!"constraints[{j}] ({C.name}): give its terms in `terms` or in \
          `constraintMatrix`, not both"
      cons := cons.set! j { C with terms := some (← cdRowTerms fuses
        s!"constraintMatrix[{j}]" M[j]!) }
  if let some Y := c.multiplierMatrix then
    let names := cons.map (·.name)
    for i in [0:parts.size] do
      let P := parts[i]!
      if P.multipliers.isSome then
        throw s!"parts[{i}] ({P.name}): give its multipliers in `multipliers` or in \
          `multiplierMatrix`, not both"
    let side (nm : String) (o : Option (Array (Array RatLit))) :
        Except String (Option (Array (Array CDMultLit))) := do
      let some M := o | pure none
      rows s!"multiplierMatrix.{nm}" M parts.size
      let mut out := #[]
      for i in [0:M.size] do
        out := out.push (← cdRowMults names s!"multiplierMatrix.{nm}[{i}]" M[i]!)
      pure (some out)
    let up ← side "upper" Y.upper
    let dn ← side "lower" Y.lower
    for i in [0:parts.size] do
      let P := parts[i]!
      let m : CDMultsLit := { upper := up.map (·[i]!), lower := dn.map (·[i]!) }
      parts := parts.set! i { P with multipliers := some m }
  let constraints := if c.constraints.isSome then some cons else none
  pure { c with
    parts := parts, constraints := constraints, demandMatrix := none,
    constraintMatrix := none, multiplierMatrix := none }

/-- A verified `capacity-design` certificate. -/
structure VerifiedCapacityDesign where
  /-- Number of fuses. -/
  f : Nat
  /-- The design. -/
  D : Design f
  /-- Names of the parts, in order (for messages). -/
  partNames : Array String
  /-- The states at which the parts are checked; `none`: every combination of fuse forces
  within the overstrength. -/
  states : Option (List (Fin f → Rat))
  /-- The linear constraints on the fuse forces (empty: none). -/
  cons : Array (Constraint f)
  /-- The multipliers of each part, in order. -/
  mults : List Mult
  /-- **Proof** of the check, over every combination (without `states` or constraints). -/
  ok : states = none → cons = #[] → D.okB = true
  /-- **Proof** of the check over the combinations that satisfy the constraints. -/
  consOk : states = none → cons ≠ #[] → D.constrainedOkB cons mults = true
  /-- **Proof** of the check at the states (with `states`). -/
  statesOk : ∀ xs, states = some xs → D.statesOkB xs = true
  /-- The amplified groups. -/
  groups : List AmpGroup
  /-- **Proof** of the check of each amplified group. -/
  groupsOk : ∀ G ∈ groups, G.okB = true

/-- Validate a raw `capacity-design` certificate. -/
def verifyCapacityDesign (c : CapacityDesignLit) : Except String VerifiedCapacityDesign := do
  let c ← cdColumns c
  unless c.kind = "capacity-design" do
    throw s!"kind: expected \"capacity-design\", got \"{c.kind}\""
  checkVector "overstrength" #[c.overstrength] 1
  let f := c.fuses.size
  needSome "parts" "protected part" c.parts.size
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
    let dem := P.demand.getD #[]
    for t in dem, q in [0:dem.size] do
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
  let mut pidx : Std.HashMap String Nat := {}
  for P in c.parts, p in [0:c.parts.size] do
    if pidx.contains P.name then throw s!"parts[{p}]: the name \"{P.name}\" is used twice"
    pidx := pidx.insert P.name p
  -- amplified groups
  let mut groups : Array {G : AmpGroup // G.okB = true} := #[]
  for g in c.amplified.getD #[], gi in [0:(c.amplified.getD #[]).size] do
    let w := s!"amplified[{gi}] ({g.name})"
    checkVector s!"{w}.factor" (#[g.factor] ++ g.omegaMin.toArray ++ g.cap.toArray)
      (1 + g.omegaMin.toArray.size + g.cap.toArray.size)
    unless 0 < g.factor.toRat ∧ g.cap.all fun x => 0 < x.toRat do
      throw s!"{w}.factor, cap: must be positive (they multiply the demand of the parts)"
    let mut fs : Array AmpFuse := #[]
    for u in g.fuses, q in [0:g.fuses.size] do
      checkVector s!"{w}.fuses[{q}]" (#[u.force] ++ u.offset.toArray) (1 + u.offset.toArray.size)
      let some k := idx.get? u.fuse | throw s!"{w}.fuses[{q}]: no fuse \"{u.fuse}\""
      let F := fuseAt k
      let R := if g.overstrength.getD false then F.over * F.hi else F.hi
      let af : AmpFuse := ⟨R, u.force.toRat, (u.offset.map RatLit.toRat).getD 0⟩
      fs := fs.push af
    let mut ps : Array AmpPart := #[]
    for a in g.parts, q in [0:g.parts.size] do
      checkVector s!"{w}.parts[{q}]" (#[a.base, a.load] ++ a.factor.toArray)
        (2 + a.factor.toArray.size)
      let some p := pidx.get? a.part | throw s!"{w}.parts[{q}]: no part \"{a.part}\""
      let P := parts.getD p { terms := [], other := 0, lo := none, hi := 0 }
      let ap : AmpPart := ⟨P.lo, P.hi, a.base.toRat, a.load.toRat, a.factor.map RatLit.toRat⟩
      ps := ps.push ap
    let G : AmpGroup := ⟨g.factor.toRat, g.omegaMin.map RatLit.toRat, g.cap.map RatLit.toRat,
      fs.toList, ps.toList⟩
    if h : G.okB = true then groups := groups.push ⟨G, h⟩
    else
      let some om := G.omegaUsed
        | throw s!"{w}: no fuse of the group has a design force above 0, so Ω is not defined"
      for P in ps, a in g.parts do
        let d := G.demand om P
        unless decide (d ≤ P.hi) do
          throw s!"{w}, part \"{a.part}\": the amplified demand {showShort d} (Ω = \
            {showShort om}, amplification {showShort (G.amp om P)}) is above its strength \
            {showShort P.hi}{beyondText d P.hi}"
        if let some lo := P.lo then
          unless decide (lo ≤ d) do
            throw s!"{w}, part \"{a.part}\": the amplified demand {showShort d} (Ω = \
              {showShort om}) is beyond its strength the other way {showShort lo}\
              {beyondText d lo}"
      throw s!"{w}: the check failed"
  let groupsL := groups.toList.map (·.1)
  have hg : ∀ G : AmpGroup, G ∈ groupsL → G.okB = true := by
    intro G hG
    simp only [groupsL, List.mem_map] at hG
    obtain ⟨x, _, rfl⟩ := hG
    exact x.2
  -- constraints
  let cl := c.constraints.getD #[]
  if c.states.isSome && !cl.isEmpty then
    throw "give either `states` or `constraints`, not both"
  let mut cidx : Std.HashMap String Nat := {}
  let mut cons : Array (Constraint f) := #[]
  for C in cl, ci in [0:cl.size] do
    let w := s!"constraints[{ci}] ({C.name})"
    if cidx.contains C.name then throw s!"{w}: the name is used twice"
    cidx := cidx.insert C.name ci
    if C.lower.isNone && C.upper.isNone then throw s!"{w}: give a lower or an upper limit"
    checkVector w (C.lower.toArray ++ C.upper.toArray)
      (C.lower.toArray.size + C.upper.toArray.size)
    if let (some l, some u) := (C.lower, C.upper) then
      unless l.toRat ≤ u.toRat do
        throw s!"{w}: lower is above upper, so no forces satisfy it"
    let mut terms : Array (Fin f × Rat) := #[]
    let ts := C.terms.getD #[]
    for t in ts, q in [0:ts.size] do
      checkVector s!"{w}.terms[{q}].factor" #[t.factor] 1
      match idx.get? t.fuse with
      | some k =>
        if h : k < f then terms := terms.push (⟨k, h⟩, t.factor.toRat)
        else throw s!"{w}.terms[{q}]: no fuse \"{t.fuse}\""
      | none => throw s!"{w}.terms[{q}]: no fuse \"{t.fuse}\""
    cons := cons.push ⟨terms.toList, C.lower.map RatLit.toRat, C.upper.map RatLit.toRat⟩
  let mut mults : Array Mult := #[]
  for P in c.parts, p in [0:c.parts.size] do
    let m := P.multipliers.getD {}
    if cl.isEmpty && P.multipliers.isSome then
      throw s!"parts[{p}] ({P.name}): multipliers without `constraints`"
    let conv (side : String) (a : Array CDMultLit) : Except String (List (Nat × Rat)) := do
      let mut out : Array (Nat × Rat) := #[]
      for y in a, q in [0:a.size] do
        let w := s!"parts[{p}] ({P.name}).multipliers.{side}[{q}]"
        checkVector w #[y.multiplier] 1
        let some j := cidx.get? y.constraint | throw s!"{w}: no constraint \"{y.constraint}\""
        out := out.push (j, y.multiplier.toRat)
      pure out.toList
    mults := mults.push ⟨← conv "upper" (m.upper.getD #[]), ← conv "lower" (m.lower.getD #[])⟩
  let multsL := mults.toList
  -- states
  if let some sts := c.states then
    let mut xs : Array (Fin f → Rat) := #[]
    for st in sts, si in [0:sts.size] do
      let some kv := st.forces.getObj?.toOption
        | throw s!"states[{si}] ({st.name}).forces: expected an object of forces by fuse name"
      let mut v : Array Rat := Array.replicate f 0
      for (nm, j) in kv.toList do
        let some k := idx.get? nm | throw s!"states[{si}] ({st.name}): no fuse \"{nm}\""
        let r ← (fromJson? (α := RatLit) j).mapError
          fun e => s!"states[{si}] ({st.name}).forces.{nm}: {e}"
        checkVector s!"states[{si}] ({st.name}).forces.{nm}" #[r] 1
        v := v.set! k r.toRat
      let vv := v
      xs := xs.push fun k => vv.getD k.val 0
    let xsL := xs.toList
    if h : D.statesOkB xsL = true then
      return ⟨f, D, partNames, some xsL, cons, multsL, fun h' => by simp at h',
        fun h' => by simp at h', fun ys hy => by
        simp only [Option.some.injEq] at hy; exact hy ▸ h, groupsL, hg⟩
    else
      for x in xs, st in sts do
        for k in List.finRange f do
          let u := D.fuses k
          unless decide (u.bot ≤ x k) && decide (x k ≤ u.top) do
            throw s!"states ({st.name}): fuse \"{(c.fuses.getD k.val default).name}\" \
              carries {showShort (x k)}, outside its range [{showShort u.bot}, \
              {showShort u.top}] up to its overstrength"
        for P in parts, p in [0:parts.size] do
          let d := P.demand x
          let w := s!"parts[{p}] ({partNames.getD p ""}) at state {st.name}"
          unless decide (d ≤ P.hi) do
            throw s!"{w}: the demand {showShort d} is above its strength {showShort P.hi}\
              {beyondText d P.hi}"
          if let some lo := P.lo then
            unless decide (lo ≤ d) do
              throw s!"{w}: the demand {showShort d} is beyond its strength the other way \
                {showShort lo}{beyondText d lo}"
      throw "the states check failed (a fuse is not well formed, or the terms of a demand are \
        not in the order of `fuses`)"
  if hcn : cons = #[] then
    if h : D.okB = true then
      return ⟨f, D, partNames, none, cons, multsL, fun _ _ => h, fun _ h' => absurd hcn h',
        fun _ h' => by simp at h', groupsL, hg⟩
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
  else
    if h : D.constrainedOkB cons multsL = true then
      return ⟨f, D, partNames, none, cons, multsL, fun _ h' => absurd h' hcn, fun _ _ => h,
        fun _ h' => by simp at h', groupsL, hg⟩
    -- why not
    for k in List.finRange f do
      let u := D.fuses k
      let w := s!"fuses[{k.val}] ({(c.fuses.getD k.val default).name})"
      unless decide u.WellFormed do
        throw s!"{w}: the strengths must be ≥ 0 and the overstrength factor ≥ 1"
    for P in parts, m in mults, p in [0:parts.size] do
      let w := s!"parts[{p}] ({partNames.getD p ""})"
      let names (ys : List (Nat × Rat)) : String :=
        ", ".intercalate (ys.map fun y => (cl.getD y.1 default).name)
      match D.cUpper cons P m.up with
      | none => throw s!"{w}: a multiplier of the upper side needs a limit its constraint does \
          not have (a positive multiplier uses the upper limit, a negative one the lower; \
          constraints {names m.up})"
      | some u =>
        unless decide (u ≤ P.hi) do
          throw <| notProved s!"{w}: with the constraints and the multipliers given, the \
            demand is at most {showShort u}, above its strength {showShort P.hi}\
            {beyondText u P.hi} (better multipliers, from an optimal dual solution, may lower \
            this bound)"
      if let some lo := P.lo then
        match D.cLower cons P m.down with
        | none => throw s!"{w}: a multiplier of the lower side needs a limit its constraint \
            does not have (a positive multiplier uses the lower limit, a negative one the \
            upper; constraints {names m.down})"
        | some lw =>
          unless decide (lo ≤ lw) do
            throw <| notProved s!"{w}: with the constraints and the multipliers given, the \
              demand is at least {showShort lw}, beyond its strength the other way \
              {showShort lo}{beyondText lw lo} (better multipliers, from an optimal dual \
              solution, may raise this bound)"
    throw "the design does not pass"

/-- `verifyCapacityDesign` of a certificate's JSON value. -/
def verifyCapacityDesignOfJson (j : Json) : Except String VerifiedCapacityDesign := do
  let c ← fromJson? (α := CapacityDesignLit) j
  verifyCapacityDesign c

/-- Parse a JSON string and `verifyCapacityDesign` it. -/
def verifyCapacityDesignJson (s : String) : Except String VerifiedCapacityDesign := do
  let j ← Json.parse s
  verifyCapacityDesignOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreReliabilityHierarchy

open Englib.Run Englib.Cert

/-- Checks `capacity-design` certificates. -/
def checkCapacityDesign : KindCheck := .json fun j => do
  let V ← verifyCapacityDesignOfJson j
  let amp := if V.groups.isEmpty then "" else
    s!"; the parts of the {V.groups.length} amplified groups hold their demands amplified by Ω"
  let main := match V.states with
    | none => if V.cons.isEmpty then s!"each of the {V.D.parts.length} protected parts holds \
        whatever the {V.f} fuses carry up to their overstrength, so the fuses can all reach \
        their strength first"
      else s!"each of the {V.D.parts.length} protected parts holds whatever the {V.f} fuses \
        carry up to their overstrength, among the forces that satisfy the {V.cons.size} linear \
        constraints (only these are covered)"
    | some xs => s!"each of the {V.D.parts.length} protected parts holds at each of the \
        {xs.length} given states of the {V.f} fuses (only these states are covered)"
  pure ("holds",
    s!"  ({main}{amp}; ",
    (["the free bodies: each part's demand as a linear function of the fuse forces (equilibrium \
       or the code's formula)",
      "the overstrength factors and resistance factors: the code's (cite issuer, edition and \
       clause), covering the real strength of the fuses (evidence)",
      "that the real system forms the intended mechanism (higher modes, hardening, dynamics): \
       not proved"] ++ (if V.cons.isEmpty then [] else
      ["the constraints: that the real fuse forces satisfy them (equilibrium, or the analysis \
        they come from)"])))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "capacity-design", check := checkCapacityDesign }]

end Englib.Cert.Kinds.CoreReliabilityHierarchy

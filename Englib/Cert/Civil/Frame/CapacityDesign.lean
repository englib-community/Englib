/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Frame.CapacityDesign.Defs
public import Std.Data.HashMap

/-!
# Plane frames: capacity design with demands proved from equilibrium (JSON)

A `frame-capacity-design` certificate: a plane frame (nodes, members, supports, fixed node loads
and variable load patterns, uniform loads along members, members pinned at both ends), the fuses
(hinge moments at member ends, axial forces of members, or load factors), and the protected
parts. Each part gives its demand as a quantity of the frame (member forces, reactions),
its expression in the fuses, and a free body: multipliers of the equilibrium equations that prove
the demand equal to that expression in every state in equilibrium with the loads. The claim:
every protected part holds in every such state whose fuses are within their overstrength.

```json
{ "kind": "frame-capacity-design",
  "coords": [[{}, {}]], "members": [{"u": 0, "v": 1}],
  "supports": [{"node": 0, "restrained": [true, true, true]}],
  "loads": [[{}, {}, {}]], "patterns": [{"name": "lateral", "loads": [[{}, {}, {}]]}],
  "overstrength": {},
  "fuses": [{"name": "hinge", "member": 2, "end": "start", "strength": {}}],
  "parts": [{"name": "beam shear", "demand": [{"member": 2, "force": "fy", "factor": {}}],
             "fuses": [{"fuse": "hinge", "factor": {}}], "other": {}, "strength": {},
             "freeBody": {"members": [{"member": 2, "weight": {}}],
                          "nodes": [{"node": 1, "weights": [{}, {}, {}]}]}}] }
```

## Main definitions

* `Cert.FrameCDLit`, `Cert.VerifiedFrameCD`, `Cert.verifyFrameCDJson`.

## Main statements

In `Englib.Cert.Civil.Frame.CapacityDesign.Meaning`:

* `Cert.VerifiedFrameCD.holds`: **every protected part holds in every state of the frame in
  equilibrium with the loads whose fuses are within their overstrength.**

## Implementation notes

Linear in the size of the frame and the free bodies (each free body's terms sorted once).

## Tags

certificate, capacity design, plastic hinge, free body, virtual work, frame, JSON
-/

@[expose] public section

open Englib.Run Englib.Hierarchy

namespace Englib.Cert

/-- A member (raw): from node `u` to node `v`. -/
structure FCDMemberLit where
  /-- Start node. -/
  u : Nat
  /-- End node. -/
  v : Nat
  /-- Pinned at both ends: no end moments (default false). -/
  pinned : Option Bool := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A uniform load along a member (raw), per unit length: `w` across it (towards the left of
the way from its start to its end), `axial` along it (from its start to its end). -/
structure FCDSpanLit where
  /-- Member. -/
  member : Nat
  /-- Load across the member, per unit length. -/
  w : RatLit
  /-- Load along the member, per unit length (default 0). -/
  axial : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A support (raw). -/
structure FCDSupportLit where
  /-- Node. -/
  node : Nat
  /-- Restrained directions: horizontal, vertical, rotation. -/
  restrained : Array Bool
  deriving FromJson, ToJson, Repr, Inhabited

/-- A variable load pattern (raw). -/
structure FCDPatternLit where
  /-- Name. -/
  name : String
  /-- Load at each node for a factor of 1: horizontal, vertical, moment. -/
  loads : Array (Array RatLit)
  deriving FromJson, ToJson, Repr, Inhabited

/-- A fuse (raw): a hinge moment at a member end, a member's axial force, or a load factor. -/
structure FCDFuseLit where
  /-- Name. -/
  name : String
  /-- The member of a hinge or an axial force. -/
  member : Option Nat := none
  /-- `"start"` or `"end"` of the member (a hinge), or `"axial"` (its axial force, tension
  positive). -/
  «end» : Option String := none
  /-- The load pattern of a load factor. -/
  pattern : Option String := none
  /-- Strength (`≥ 0`). -/
  strength : RatLit
  /-- Strength the other way, as a magnitude (default: `strength`). -/
  reverse : Option RatLit := none
  /-- Overstrength factor (default: the certificate's for a hinge, 1 for a load factor). -/
  overstrength : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- One term of a demand (raw): `factor` times a member force, a node's load plus reaction, or a
load factor. -/
structure FCDQtyLit where
  /-- Member. -/
  member : Option Nat := none
  /-- `"fx"`, `"fy"`, `"ms"` or `"me"`. -/
  force : Option String := none
  /-- Node. -/
  node : Option Nat := none
  /-- Direction at the node: 0, 1, 2. -/
  dof : Option Nat := none
  /-- Load pattern. -/
  pattern : Option String := none
  /-- A section of the member, at this fraction of its length from its start (`Frame.atT`;
  default: the member's ends). -/
  «at» : Option RatLit := none
  /-- Factor. -/
  factor : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One term of an expression in the fuses (raw). -/
structure FCDTermLit where
  /-- Name of the fuse. -/
  fuse : String
  /-- Factor. -/
  factor : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A multiplier of a member's moment balance (raw). -/
structure FCDMemberWLit where
  /-- Member. -/
  member : Nat
  /-- Multiplier. -/
  weight : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Multipliers of a node's three balances (raw). -/
structure FCDNodeWLit where
  /-- Node. -/
  node : Nat
  /-- Multipliers: horizontal, vertical, moment. -/
  weights : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Multipliers of a pinned member's end moments, `ms = 0` and `me = 0` (raw). -/
structure FCDPinWLit where
  /-- Member. -/
  member : Nat
  /-- Multipliers: start, end. -/
  weights : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A free body (raw). -/
structure FCDBodyLit where
  /-- Member multipliers (default none). -/
  members : Option (Array FCDMemberWLit) := none
  /-- Node multipliers (default none). -/
  nodes : Option (Array FCDNodeWLit) := none
  /-- Multipliers of the end moments of pinned members (default none). -/
  pins : Option (Array FCDPinWLit) := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A protected part (raw). -/
structure FCDPartLit where
  /-- Name. -/
  name : String
  /-- Its demand, as a quantity of the frame. -/
  demand : Array FCDQtyLit
  /-- Its expression in the fuses, in the order of `fuses`, each once. -/
  fuses : Array FCDTermLit
  /-- The constant of the expression (default 0). -/
  other : Option RatLit := none
  /-- Strength. -/
  strength : RatLit
  /-- Strength the other way, as a magnitude (default: `strength`). -/
  reverse : Option RatLit := none
  /-- No limit the other way (default false). -/
  oneSided : Option Bool := none
  /-- The free body that proves the expression. -/
  freeBody : FCDBodyLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `frame-capacity-design` certificate. -/
structure FrameCDLit where
  /-- Must be `"frame-capacity-design"`. -/
  kind : String
  /-- Node coordinates. -/
  coords : Array (Array RatLit)
  /-- Members. -/
  members : Array FCDMemberLit
  /-- Supports. -/
  supports : Array FCDSupportLit
  /-- Fixed loads at each node. -/
  loads : Array (Array RatLit)
  /-- Fixed uniform loads along members (default none). -/
  spanLoads : Option (Array FCDSpanLit) := none
  /-- Variable load patterns. -/
  patterns : Option (Array FCDPatternLit) := none
  /-- Overstrength factor of the hinges (`≥ 1`). -/
  overstrength : RatLit
  /-- The fuses. -/
  fuses : Array FCDFuseLit
  /-- The protected parts. -/
  parts : Array FCDPartLit
  deriving FromJson, ToJson, Repr

/-- A verified `frame-capacity-design` certificate. -/
structure VerifiedFrameCD where
  /-- Nodes. -/
  n : Nat
  /-- Members. -/
  m : Nat
  /-- The frame. -/
  F : Frame n m
  /-- Supports and loads. -/
  L : Frame.Loading n
  /-- Span loads and pinned members. -/
  sp : Frame.Spans m
  /-- Number of fuses. -/
  f : Nat
  /-- The form of each fuse. -/
  fuseForm : Fin f → List (Nat × Rat)
  /-- The hierarchy. -/
  D : Design f
  /-- The free body and demand of each part. -/
  bodies : List (Frame.FreeBody n m × List (Nat × Rat))
  /-- **Proof** of the check. -/
  ok : F.capacityB L sp fuseForm D bodies = true
  /-- The fuses that are axial forces: the fuse, its member and the bound `ℓ` of the length. -/
  axial : List (Fin f × Fin m × Rat)
  /-- **Proof** that each axial fuse is `axialT` with `ℓ` at least the length. -/
  axialOk : ∀ e ∈ axial, fuseForm e.1 = F.axialT e.2.1 e.2.2 ∧ 0 < e.2.2 ∧
    0 < F.lenSq e.2.1 ∧ F.lenSq e.2.1 ≤ e.2.2 ^ 2

/-- An upper bound of `√q` (for `q ≥ 0`): the square root of `q` to `10⁻⁶` of its
denominator, rounded up; checked by `ℓ² ≥ q` before use. -/
def axialBound (q : Rat) : Rat :=
  ((Nat.sqrt (q.num.toNat * q.den * 1000000000000) + 1 : Nat) : Rat) / (1000000 * q.den)

/-- A quantity number in words (for messages). -/
def fcdQtyText (n m : Nat) (names : Array String) (q : Nat) : String :=
  if q = 0 then "the constant" else
  let r := q - 1
  if r < 4 * m then
    s!"{#["fx", "fy", "ms", "me"].getD (r % 4) ""} of member {r / 4}"
  else if r - 4 * m < 3 * n then
    s!"the load plus reaction of node {(r - 4 * m) / 3} in direction {(r - 4 * m) % 3}"
  else s!"the factor of pattern {names.getD (r - 4 * m - 3 * n) "?"}"

/-- Validate a raw `frame-capacity-design` certificate. -/
def verifyFrameCD (c : FrameCDLit) : Except String VerifiedFrameCD := do
  unless c.kind = "frame-capacity-design" do
    throw s!"kind: expected \"frame-capacity-design\", got \"{c.kind}\""
  let n := c.coords.size
  let m := c.members.size
  checkMatrix "coords" c.coords n 2
  checkMatrix "loads" c.loads n 3
  checkVector "overstrength" #[c.overstrength] 1
  let pats := c.patterns.getD #[]
  for p in pats, v in [0:pats.size] do checkMatrix s!"patterns[{v}].loads" p.loads n 3
  let mut restr : Array Bool := Array.replicate (3 * n) false
  for s in c.supports, j in [0:c.supports.size] do
    unless s.node < n do throw s!"supports[{j}]: node {s.node} out of range (n = {n})"
    unless s.restrained.size = 3 do throw s!"supports[{j}]: expected 3 restraint flags"
    for k in [0:3] do
      if s.restrained.getD k false then restr := restr.set! (3 * s.node + k) true
  let restrA := restr
  if hu : ∀ j : Fin m, c.members[j].u < n ∧ c.members[j].v < n then
    let F : Frame n m :=
      { x := fun i => entry c.coords i 0
        y := fun i => entry c.coords i 1
        start := fun j => ⟨c.members[j].u, (hu j).1⟩
        stop := fun j => ⟨c.members[j].v, (hu j).2⟩ }
    let nv := pats.size
    let L : Frame.Loading n :=
      { restrained := fun i k => restrA.getD (3 * i.val + k.val) false
        fixed := fun i k => entry c.loads i k
        nv
        pat := fun v i k => entry (pats.getD v.val default).loads i k }
    -- span loads and pinned members
    let mut sw : Array Rat := Array.replicate m 0
    let mut sa : Array Rat := Array.replicate m 0
    for e in c.spanLoads.getD #[], q in [0:(c.spanLoads.getD #[]).size] do
      unless e.member < m do throw s!"spanLoads[{q}]: member {e.member} out of range (m = {m})"
      checkVector s!"spanLoads[{q}]" (#[e.w] ++ e.axial.toArray) (1 + e.axial.toArray.size)
      sw := sw.modify e.member (· + e.w.toRat)
      sa := sa.modify e.member (· + (e.axial.map RatLit.toRat).getD 0)
    let swA := sw
    let saA := sa
    let pinA := c.members.map (·.pinned.getD false)
    let sp : Frame.Spans m :=
      ⟨fun j => swA.getD j.val 0, fun j => saA.getD j.val 0, fun j => pinA.getD j.val false⟩
    let mut patIdx : Std.HashMap String Nat := {}
    for p in pats, v in [0:nv] do
      if patIdx.contains p.name then throw s!"patterns[{v}]: the name \"{p.name}\" is used twice"
      patIdx := patIdx.insert p.name v
    -- fuses
    let f := c.fuses.size
    let γ := c.overstrength.toRat
    let mut fuseIdx : Std.HashMap String Nat := {}
    let mut vars : Array (List (Nat × Rat)) := #[]
    let mut axialL : Array (Nat × Nat × Rat) := #[]
    let mut fuseArr : Array Fuse := #[]
    for u in c.fuses, k in [0:f] do
      let w := s!"fuses[{k}] ({u.name})"
      if fuseIdx.contains u.name then throw s!"{w}: the name is used twice"
      fuseIdx := fuseIdx.insert u.name k
      checkVector w (#[u.strength] ++ u.reverse.toArray ++ u.overstrength.toArray)
        (1 + u.reverse.toArray.size + u.overstrength.toArray.size)
      let (q, defOver) ← match u.member, u.pattern with
        | some j, none =>
          if hj : j < m then
            let jj : Fin m := ⟨j, hj⟩
            match u.end with
            | some "start" => pure ([(Frame.idMember jj 2, (1 : Rat))], γ)
            | some "end" => pure ([(Frame.idMember jj 3, (1 : Rat))], γ)
            | some "axial" =>
              let l2 := F.lenSq jj
              unless decide (0 < l2) do throw s!"{w}: member {j} has length 0"
              let ℓ := axialBound l2
              axialL := axialL.push (k, j, ℓ)
              pure (F.axialT jj ℓ, γ)
            | _ => throw s!"{w}: \"end\" must be \"start\", \"end\" or \"axial\""
          else throw s!"{w}: member {j} out of range (m = {m})"
        | none, some p =>
          match patIdx.get? p with
          | some v => pure ([(Frame.idLam n m v, (1 : Rat))], (1 : Rat))
          | none => throw s!"{w}: no load pattern \"{p}\""
        | _, _ => throw s!"{w}: give either a member and its end, or a load pattern"
      vars := vars.push q
      fuseArr := fuseArr.push
        { lo := -(u.reverse.getD u.strength).toRat, hi := u.strength.toRat,
          over := (u.overstrength.map RatLit.toRat).getD defOver }
    let varsA := vars
    let fuseA := fuseArr
    let fuseForm : Fin f → List (Nat × Rat) := fun k => varsA.getD k.val []
    -- parts
    let mut parts : Array (Part f) := #[]
    let mut bodies : Array (Frame.FreeBody n m × List (Nat × Rat)) := #[]
    needSome "parts" "protected part" c.parts.size
    for P in c.parts, p in [0:c.parts.size] do
      let w := s!"parts[{p}] ({P.name})"
      checkVector w (#[P.strength] ++ P.reverse.toArray ++ P.other.toArray)
        (1 + P.reverse.toArray.size + P.other.toArray.size)
      let mut demand : Array (Nat × Rat) := #[]
      for t in P.demand, q in [0:P.demand.size] do
        let wq := s!"{w}.demand[{q}]"
        checkVector wq #[t.factor] 1
        if t.at.isSome && t.member.isNone then
          throw s!"{wq}: \"at\" is for a member's forces"
        let form ← match t.member, t.node, t.pattern with
          | some j, none, none =>
            if hj : j < m then
              let r := match t.force with
                | some "fx" => 0 | some "fy" => 1 | some "ms" => 2 | some "me" => 3 | _ => 4
              if r < 4 then
                match t.at with
                | none => pure [(Frame.idMember (⟨j, hj⟩ : Fin m) r, (1 : Rat))]
                | some a =>
                  checkVector s!"{wq}.at" #[a] 1
                  let a := a.toRat
                  unless decide (0 ≤ a ∧ a ≤ 1) do
                    throw s!"{wq}: \"at\" must be between 0 and 1, got {showShort a}"
                  pure (F.atT sp ⟨j, hj⟩ r a)
              else throw s!"{wq}: \"force\" must be fx, fy, ms or me"
            else throw s!"{wq}: member {j} out of range (m = {m})"
          | none, some i, none =>
            if hi : i < n then
              let k := t.dof.getD 3
              if hk : k < 3 then pure [(Frame.idNode m (⟨i, hi⟩ : Fin n) ⟨k, hk⟩, (1 : Rat))]
              else throw s!"{wq}: \"dof\" must be 0, 1 or 2"
            else throw s!"{wq}: node {i} out of range (n = {n})"
          | none, none, some pn =>
            match patIdx.get? pn with
            | some v => pure [(Frame.idLam n m v, (1 : Rat))]
            | none => throw s!"{wq}: no load pattern \"{pn}\""
          | _, _, _ => throw s!"{wq}: give one of a member, a node or a load pattern"
        demand := demand ++ (Frame.scaleT t.factor.toRat form).toArray
      let mut terms : Array (Fin f × Rat) := #[]
      for t in P.fuses, q in [0:P.fuses.size] do
        checkVector s!"{w}.fuses[{q}].factor" #[t.factor] 1
        let k := (fuseIdx.get? t.fuse).getD f
        if h : k < f then terms := terms.push (⟨k, h⟩, t.factor.toRat)
        else throw s!"{w}.fuses[{q}]: no fuse \"{t.fuse}\""
      let mut mw : Array (Fin m × Rat) := #[]
      let fbM := P.freeBody.members.getD #[]
      let fbN := P.freeBody.nodes.getD #[]
      for e in fbM, q in [0:fbM.size] do
        checkVector s!"{w}.freeBody.members[{q}].weight" #[e.weight] 1
        if h : e.member < m then mw := mw.push (⟨e.member, h⟩, e.weight.toRat)
        else throw s!"{w}.freeBody.members[{q}]: member {e.member} out of range"
      let mut nw : Array (Fin n × Rat × Rat × Rat) := #[]
      for e in fbN, q in [0:fbN.size] do
        checkVector s!"{w}.freeBody.nodes[{q}].weights" e.weights 3
        if h : e.node < n then
          nw := nw.push (⟨e.node, h⟩, vecEntry e.weights 0, vecEntry e.weights 1,
            vecEntry e.weights 2)
        else throw s!"{w}.freeBody.nodes[{q}]: node {e.node} out of range"
      parts := parts.push
        { terms := terms.toList, other := (P.other.map RatLit.toRat).getD 0,
          lo := if P.oneSided.getD false then none else some (-(P.reverse.getD P.strength).toRat)
          hi := P.strength.toRat }
      let mut pw : Array (Fin m × Rat × Rat) := #[]
      let fbP := P.freeBody.pins.getD #[]
      for e in fbP, q in [0:fbP.size] do
        checkVector s!"{w}.freeBody.pins[{q}].weights" e.weights 2
        if h : e.member < m then
          unless pinA.getD e.member false do
            throw s!"{w}.freeBody.pins[{q}]: member {e.member} is not pinned"
          pw := pw.push (⟨e.member, h⟩, vecEntry e.weights 0, vecEntry e.weights 1)
        else throw s!"{w}.freeBody.pins[{q}]: member {e.member} out of range"
      bodies := bodies.push (⟨mw.toList, nw.toList, pw.toList⟩, demand.toList)
    let D : Design f := { fuses := fun k => fuseA.getD k.val default, parts := parts.toList }
    -- the axial fuses, with their proofs
    let mut axs : Array {e : Fin f × Fin m × Rat // fuseForm e.1 = F.axialT e.2.1 e.2.2 ∧
        0 < e.2.2 ∧ 0 < F.lenSq e.2.1 ∧ F.lenSq e.2.1 ≤ e.2.2 ^ 2} := #[]
    for (k, j, ℓ) in axialL do
      if hk : k < f then
        if hj : j < m then
          if h : fuseForm ⟨k, hk⟩ = F.axialT ⟨j, hj⟩ ℓ ∧ 0 < ℓ ∧ 0 < F.lenSq ⟨j, hj⟩ ∧
              F.lenSq ⟨j, hj⟩ ≤ ℓ ^ 2 then
            axs := axs.push ⟨(⟨k, hk⟩, ⟨j, hj⟩, ℓ), h⟩
          else throw s!"fuses[{k}]: the bound of the length of member {j} failed"
    let axL := axs.toList.map (·.1)
    have hax : ∀ e : Fin f × Fin m × Rat, e ∈ axL →
        fuseForm e.1 = F.axialT e.2.1 e.2.2 ∧ 0 < e.2.2 ∧ 0 < F.lenSq e.2.1 ∧
          F.lenSq e.2.1 ≤ e.2.2 ^ 2 := by
      intro e he
      simp only [axL, List.mem_map] at he
      obtain ⟨x, _, rfl⟩ := he
      exact x.2
    if h : F.capacityB L sp fuseForm D bodies.toList = true then
      pure ⟨n, m, F, L, sp, f, fuseForm, D, bodies.toList, h, axL, hax⟩
    else
      -- why not
      for k in List.finRange f do
        let u := D.fuses k
        let w := s!"fuses[{k.val}] ({(c.fuses.getD k.val default).name})"
        unless decide (0 ≤ u.hi) do throw s!"{w}: the strength must be ≥ 0"
        unless decide (u.lo ≤ 0) do throw s!"{w}: the reverse strength must be ≥ 0"
        unless decide (1 ≤ u.over) do
          throw s!"{w}: the overstrength factor {showShort u.over} must be ≥ 1"
      let inc := F.incArr
      let names := pats.map (·.name)
      for P in parts, e in bodies, p in [0:parts.size] do
        let w := s!"parts[{p}] ({(c.parts.getD p default).name})"
        unless increasingB P.terms do
          throw s!"{w}: list the fuses of the expression in the order of `fuses`, each once"
        let R := Frame.combine ((e.2 ++ Frame.scaleT (-1) (Frame.rhsT fuseForm P) ++
          Frame.scaleT (-1) (F.comboT L sp inc e.1)).mergeSort (fun a b => a.1 ≤ b.1))
        if let some t := R.find? (·.2 != 0) then
          throw s!"{w}: the free body does not prove the demand: {fcdQtyText n m names t.1} \
            is left with the factor {showShort t.2} (the demand may not be fixed by the fuses \
            and loads alone)"
        let up := D.upper P
        unless decide (up ≤ P.hi) do
          throw s!"{w}: with the fuses at their overstrength, the demand can reach \
            {showShort up}, above its strength {showShort P.hi}{beyondText up P.hi}: it could \
            fail before the fuses"
        if let some lo := P.lo then
          let lw := D.lower P
          unless decide (lo ≤ lw) do
            throw s!"{w}: with the fuses at their overstrength, the demand can reach \
              {showShort lw} the other way, beyond its strength {showShort lo}\
              {beyondText lw lo}: it could fail before the fuses"
      throw "the design does not pass"
  else throw s!"members: a node is out of range (n = {n})"

/-- `verifyFrameCD` of a certificate's JSON value. -/
def verifyFrameCDOfJson (j : Json) : Except String VerifiedFrameCD := do
  let c ← fromJson? (α := FrameCDLit) j
  verifyFrameCD c

/-- Parse a JSON string and `verifyFrameCD` it. -/
def verifyFrameCDJson (s : String) : Except String VerifiedFrameCD := do
  let j ← Json.parse s
  verifyFrameCDOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilFrameCapacityDesign

open Englib.Run Englib.Cert

/-- Checks `frame-capacity-design` certificates. -/
def checkFrameCD : KindCheck := .json fun j => do
  let V ← verifyFrameCDOfJson j
  pure ("holds",
    s!"  (each of the {V.D.parts.length} protected parts holds in every state of the frame in \
      equilibrium with the loads whose {V.f} fuses are within their overstrength, each demand \
      proved from equilibrium by its free body; ",
    ["the frame model: plane, loads at nodes and uniform along members, pinned members \
       without end moments",
      "the overstrength and resistance factors and the parts to protect: the code's (cite \
       issuer, edition and clause), the overstrength covering the real strength (evidence)",
      "that the real frame forms the intended mechanism (higher modes, hardening, dynamics): \
       not proved"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frame-capacity-design", check := checkFrameCD }]

end Englib.Cert.Kinds.CivilFrameCapacityDesign

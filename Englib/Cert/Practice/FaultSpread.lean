/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.FaultSpread.Defs

/-!
# Fault-spread certificates (JSON)

A `fault-spread` certificate claims that no fault starting where faults start can reach a
hazard, given the arrows of what affects what and the barriers that stop faults.

```json
{ "kind": "fault-spread",
  "parts": [ { "name": "charger", "start": true },
             { "name": "fuse", "barrier": true },
             { "name": "battery", "hazard": true } ],
  "arrows": [ ["charger", "fuse"], ["fuse", "battery"] ] }
```

## Main definitions

* `Cert.FaultSpreadLit`, `Cert.VerifiedFaultSpread`, `Cert.verifyFaultSpreadJson`.

## Main statements

* `Cert.VerifiedFaultSpread.safe` (in `Englib.Cert.Practice.FaultSpread.Meaning`): no fault reaches
  a hazard.

## Implementation notes

The checker finds every part a fault can reach (one pass, breadth first), then checks in one
pass that this set is closed and holds no hazard: that check is what the proof rests on. If a
hazard is reached, the refusal gives the path the fault takes.

## Tags

certificate, JSON, fault propagation, barrier, hazard
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One part (raw). -/
structure SpreadPartLit where
  /-- Its name. -/
  name : String
  /-- A fault can start here. -/
  start : Option Bool := none
  /-- A fault reaching it goes no further. -/
  barrier : Option Bool := none
  /-- A fault must not reach it. -/
  hazard : Option Bool := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure FaultSpreadLit where
  /-- Must be `"fault-spread"`. -/
  kind : String
  /-- The parts. -/
  parts : Array SpreadPartLit
  /-- The arrows `[from, to]`: a fault in `from` can cause one in `to`. -/
  arrows : Array (Array String)
  deriving FromJson, ToJson, Repr

/-- A verified fault-spread certificate. -/
structure VerifiedFaultSpread where
  /-- Number of parts. -/
  n : Nat
  /-- The network. -/
  net : FaultSpread.Net n
  /-- The parts a fault can reach (a closed set). -/
  reached : Fin n → Bool
  /-- **Proof**: closed, and no hazard in it. -/
  ok : net.Check reached
  /-- How many parts a fault can reach, and how many hazards. -/
  counts : Nat × Nat

/-- Validate a raw `fault-spread` certificate. -/
def verifyFaultSpread (c : FaultSpreadLit) : Except String VerifiedFaultSpread := do
  unless c.kind = "fault-spread" do
    throw s!"kind: expected \"fault-spread\", got \"{c.kind}\""
  let n := c.parts.size
  if hn : n = 0 then throw "parts: none given"
  else
  let mut index : Std.HashMap String Nat := {}
  for p in c.parts do
    if index.contains p.name then throw s!"parts: \"{p.name}\" is listed twice"
    index := index.insert p.name index.size
  let mut arrows : Array (Nat × Nat) := #[]
  let mut out : Array (Array Nat) := Array.replicate n #[]
  for a in c.arrows, k in [0:c.arrows.size] do
    unless a.size = 2 do throw s!"arrows[{k}]: give two parts, [from, to]"
    let get (s : String) : Except String Nat := match index.get? s with
      | some i => pure i
      | none => throw s!"arrows[{k}]: there is no part \"{s}\""
    let i ← get a[0]!
    let j ← get a[1]!
    arrows := arrows.push (i, j)
    out := out.modify i (·.push j)
  let flag (f : SpreadPartLit → Option Bool) (i : Nat) : Bool :=
    (f (c.parts.getD i default)).getD false
  -- breadth first from the starts, remembering how each part was reached
  let mut seen := Array.replicate n false
  let mut from_ : Array (Option Nat) := Array.replicate n none
  let mut queue : Array Nat := #[]
  for i in [0:n] do
    if flag (·.start) i then
      seen := seen.set! i true
      queue := queue.push i
  let mut head := 0
  -- each part enters the queue at most once
  for _ in [0:n] do
    if h : head < queue.size then
      let i := queue[head]
      head := head + 1
      unless flag (·.barrier) i do
        for j in out.getD i #[] do
          unless seen.getD j false do
            seen := seen.set! j true
            from_ := from_.set! j (some i)
            queue := queue.push j
  -- a hazard reached: give the path
  for i in [0:n] do
    if flag (·.hazard) i && seen.getD i false then
      let mut path : List Nat := [i]
      let mut k := i
      for _ in [0:n] do
        match from_.getD k none with
        | some p => path := p :: path; k := p
        | none => pure ()
      let names := path.map fun j => (c.parts.getD j default).name
      throw s!"a fault can reach the hazard \"{(c.parts.getD i default).name}\": \
        {" → ".intercalate names}. Fix: put a barrier on this path (a fuse, a wall, a \
        watchdog), or remove one of its arrows"
  let toFin (i : Nat) : Fin n := if h : i < n then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hn⟩
  let net : FaultSpread.Net n :=
    { arrows := arrows.toList.map fun (i, j) => (toFin i, toFin j)
      source := fun i => flag (·.start) i
      barrier := fun i => flag (·.barrier) i
      hazard := fun i => flag (·.hazard) i }
  let S : Fin n → Bool := fun i => seen.getD i false
  let hazards := (List.range n).filter (flag (·.hazard))
  needSome "parts.start" "part where a fault starts" ((List.range n).countP (flag (·.start)))
  needSome "parts.hazard" "hazard" hazards.length
  if h : net.Check S then
    pure ⟨n, net, S, h, ((List.range n).filter (seen.getD · false)).length, hazards.length⟩
  else throw "fault spread: the check does not close (a problem in the checker: please report)"

/-- `verifyFaultSpread` of a certificate's JSON value. -/
def verifyFaultSpreadOfJson (j : Json) : Except String VerifiedFaultSpread := do
  let c ← fromJson? (α := FaultSpreadLit) j
  verifyFaultSpread c

/-- Parse a JSON string and `verifyFaultSpread` it. -/
def verifyFaultSpreadJson (s : String) : Except String VerifiedFaultSpread := do
  let j ← Json.parse s
  verifyFaultSpreadOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeFaultSpread

open Englib.Run Englib.Cert

/-- Checks `fault-spread` certificates. -/
def checkFaultSpread : KindCheck := .json fun j => do
  let V ← verifyFaultSpreadOfJson j
  pure ("faults-contained", s!"  ({V.n} parts; a fault can reach {V.counts.1} of them; it \
    reaches no hazard ({V.counts.2} listed); ",
    ["every way a fault can spread is drawn as an arrow", "each barrier stops faults as drawn"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fault-spread", check := checkFaultSpread }]

end Englib.Cert.Kinds.PracticeFaultSpread

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Machine.Tools.Defs

/-!
# Toolkit certificates (JSON)

A `tools` certificate lists a design's fasteners and claims that a toolkit turns them all, with
at most so many different tools.

```json
{ "kind": "tools", "kit": ["spanner 13", "spanner 16", "hex key 6"], "maxTools": 3,
  "fasteners": [ { "name": "motor mount", "thread": "M10", "head": "hex" } ] }
```

`head`: `hex` (ISO size), `hex-din` (older DIN size), `socket`, `button` (or countersunk),
`grub`. `kit` and `maxTools` are optional: without them, the report only lists the tools needed.

## Main definitions

* `Cert.ToolsLit`, `Cert.VerifiedTools`, `Cert.verifyToolsJson`.

## Main statements

* `Cert.VerifiedTools.in_kit`, `Cert.VerifiedTools.few_tools`.

## Tags

certificate, JSON, toolkit, spanner, hex key, assembly
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One fastener (raw). -/
structure FastenerLit where
  /-- Where it is. -/
  name : String
  /-- Its thread, such as `M10`. -/
  thread : String
  /-- Its head: `hex`, `hex-din`, `socket`, `button` or `grub`. -/
  head : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure ToolsLit where
  /-- Must be `"tools"`. -/
  kind : String
  /-- The toolkit, tools written like `spanner 16` or `hex key 8`. -/
  kit : Option (Array String) := none
  /-- The most different tools the design may need. -/
  maxTools : Option Nat := none
  /-- The fasteners. -/
  fasteners : Array FastenerLit
  deriving FromJson, ToJson, Repr

/-- A verified toolkit certificate. -/
structure VerifiedTools where
  /-- Number of fasteners. -/
  n : Nat
  /-- The tool each needs. -/
  need : Fin n → String
  /-- The kit. -/
  kit : List String
  /-- The most different tools allowed. -/
  most : Nat
  /-- **Proof** of the check. -/
  ok : Tools.Check need kit most
  /-- The raw fasteners, for the report. -/
  raw : Array FastenerLit
  /-- Whether a kit was given. -/
  kitGiven : Bool

/-- **Every fastener can be turned with a tool from the kit.** -/
theorem VerifiedTools.in_kit (V : VerifiedTools) (i : Fin V.n) : V.need i ∈ V.kit :=
  V.ok.1 i

/-- **The design needs at most `most` different tools.** -/
theorem VerifiedTools.few_tools (V : VerifiedTools) :
    ((List.finRange V.n).map V.need).eraseDups.length ≤ V.most := V.ok.2

/-- How many fastener names a message lists for one tool. -/
def toolsShown : Nat := 3

/-- Names in words, at most `toolsShown` of them. -/
def namesText (xs : List String) : String :=
  let more := if xs.length > toolsShown then s!" and {xs.length - toolsShown} more" else ""
  ", ".intercalate (xs.take toolsShown) ++ more

/-- Each tool the design needs, with the fasteners that need it, most used first. -/
def toolUse (needs : Array String) (raw : Array FastenerLit) : List (String × List String) :=
  let tools := needs.toList.eraseDups
  let use := tools.map fun t =>
    (t, ((List.range needs.size).filter (needs.getD · "" == t)).map fun i =>
      (raw.getD i default).name)
  (use.toArray.qsort fun a b => b.2.length < a.2.length).toList

/-- For a hex head: the other hex size (ISO or DIN) on the same thread, if its spanner is in the
kit, in words; nothing otherwise. Other heads are not swapped: a grub screw or a countersunk
screw cannot simply become another kind. -/
def otherHex (f : FastenerLit) (kit : List String) : String :=
  let other := match f.head with
    | "hex" => some ("DIN", Tools.Head.hexDin)
    | "hex-din" => some ("ISO", Tools.Head.hexIso)
    | _ => none
  match other with
  | some (nm, h) => match Tools.toolFor f.thread h with
    | some t => if kit.contains t then s!": or use the {nm} hex size, {t}, already in the kit"
      else ""
    | none => ""
  | none => ""

/-- Validate a raw `tools` certificate. -/
def verifyTools (c : ToolsLit) : Except String VerifiedTools := do
  unless c.kind = "tools" do throw s!"kind: expected \"tools\", got \"{c.kind}\""
  let n := c.fasteners.size
  if n = 0 then throw "fasteners: none given"
  let mut needs : Array String := #[]
  for f in c.fasteners do
    let some h := Tools.Head.ofName? f.head
      | throw s!"{f.name}: the head \"{f.head}\" is not one of hex, hex-din, socket, button, \
          grub"
    if (Tools.sizes.find? f.thread).isNone then
      throw s!"{f.name}: \"{f.thread}\" is not in the catalog ({", ".intercalate
        Tools.sizes.names})"
    let some t := Tools.toolFor f.thread h
      | throw s!"{f.name}: the catalog has no tool size for a {f.head} head on {f.thread}"
    needs := needs.push t
  let use := toolUse needs c.fasteners
  let kit := (c.kit.map (·.toList)).getD (use.map (·.1))
  let most := c.maxTools.getD use.length
  -- refusals: tools missing from the kit, then too many tools
  let missing := use.filter fun (t, _) => !kit.contains t
  unless missing.isEmpty do
    let lines := missing.map fun (t, who) =>
      let f := c.fasteners.toList.find? (·.name == who.headD "") |>.getD default
      s!"{t} (for {namesText who}{otherHex f kit})"
    throw s!"the kit cannot turn every fastener. Missing: {"; ".intercalate lines}. Fix: add \
      {", ".intercalate (missing.map (·.1))} to the kit"
  if most < use.length then
    let rare := (use.reverse.take (use.length - most)).map fun (t, who) =>
      s!"{t} (only for {namesText who})"
    throw s!"the design needs {use.length} different tools, more than the {most} allowed. \
      The least used: {"; ".intercalate rare}. Fix: change those fasteners to sizes whose tools \
      are already needed"
  let need : Fin n → String := fun i => needs.getD i ""
  if h : Tools.Check need kit most then pure ⟨n, need, kit, most, h, c.fasteners, c.kit.isSome⟩
  else throw "tools: the check does not close (a problem in the checker: please report)"

/-- The report: the tools needed and how often, and kit tools never used. -/
def toolsAdvice (V : VerifiedTools) : String :=
  let needs := (List.finRange V.n).toArray.map V.need
  let use := toolUse needs V.raw
  let list := ", ".intercalate (use.map fun (t, who) => s!"{t} ({who.length})")
  let unused := V.kit.filter fun t => !use.any (·.1 == t)
  let u := if V.kitGiven && !unused.isEmpty then
    s!"; never used, could leave the kit: {", ".intercalate unused}" else ""
  s!"{V.n} fasteners, {use.length} different tools: {list}{u}"

/-- `verifyTools` of a certificate's JSON value. -/
def verifyToolsOfJson (j : Json) : Except String VerifiedTools := do
  let c ← fromJson? (α := ToolsLit) j
  verifyTools c

/-- Parse a JSON string and `verifyTools` it. -/
def verifyToolsJson (s : String) : Except String VerifiedTools := do
  let j ← Json.parse s
  verifyToolsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalMachineTools

open Englib.Run Englib.Cert

/-- Checks `tools` certificates. -/
def checkTools : KindCheck := .json fun j => do
  let V ← verifyToolsOfJson j
  pure ("toolkit-enough", s!"  ({toolsAdvice V}; ",
    ["every fastener is listed with its thread and head", "there is room to reach each \
      fastener with its tool"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tools", check := checkTools }]

end Englib.Cert.Kinds.MechanicalMachineTools

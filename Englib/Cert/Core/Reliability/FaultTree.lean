/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Reliability.FaultTree.Defs
public import Englib.Core.Reliability.SinglePoint.Defs
public import Englib.Cert.Core.Formula.Robust

/-!
# Certificates: a bound on the probability of failure (fault tree)

```json
{ "kind": "fault-tree",
  "events": [ {"name": "pump A fails", "lo": {...}, "hi": {...}}, ... ],
  "independent": true,
  "top": {"or": [ {"and": [ {"event": 0}, {"event": 1} ]}, {"event": 2} ]},
  "limit": 0.001 }
```

`events` are the basic events, each with a range for its probability (over the same period, for
example one year). `top` is the tree: `{"event": i}`, `{"and": [...]}` (all inputs happen),
`{"or": [...]}` (at least one happens) or `{"atLeast": k, "of": [...]}` (at least `k` of the inputs
happen, for example 2 of 3 sensors). The checker proves that the top event's probability is at
most `limit`, for every probability model that fits the ranges
(`Englib.Core.Reliability.FaultTree`).

With `"independent": true`, the basic events are assumed independent, and gates whose inputs share
no basic event use the product rule. With `false`, nothing is assumed about dependence (common
causes included), and the bounds are wider.

## Main definitions

* `Cert.FaultTreeLit`, `Cert.VerifiedFaultTree`, `Cert.verifyFaultTreeJson`.

## Main statements

* `Cert.VerifiedFaultTree.prob_le`: **the probability of the top event is at most `limit`**.

## Tags

certificate, JSON, reliability, fault tree, probability of failure, risk
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FaultTreeLit where
  /-- Must be `"fault-tree"`. -/
  kind : String
  /-- Basic events and the ranges of their probabilities. -/
  events : Array InputLit
  /-- Are the basic events independent? -/
  independent : Bool
  /-- The tree (JSON). -/
  top : Json
  /-- The claimed bound on the top event's probability. -/
  limit : RatLit
  /-- Also claim that no basic event causes the top event on its own. -/
  singleFailure : Option Bool := none
  deriving FromJson, ToJson

/-- Read a tree; `n` is the number of basic events. -/
partial def parseFaultTree (n : Nat) (j : Json) : Except String FaultTree := do
  if let .ok i := j.getObjValAs? Nat "event" then
    unless i < n do throw s!"top: event {i} does not exist (there are {n})"
    return .basic i
  let gate (name : String) (mk : FaultTree → FaultTree → FaultTree) :
      Except String (Option FaultTree) := do
    match j.getObjValAs? (Array Json) name with
    | .ok args =>
      if args.isEmpty then throw s!"top: an \"{name}\" gate needs at least one input"
      let ts ← args.mapM (parseFaultTree n)
      pure (some ((ts.extract 1 ts.size).foldl mk ts[0]!))
    | .error _ => pure none
  if let some t ← gate "and" .and then return t
  if let some t ← gate "or" .or then return t
  if let .ok k := j.getObjValAs? Nat "atLeast" then
    let args ← match j.getObjValAs? (Array Json) "of" with
      | .ok a => pure a
      | .error _ => throw "top: an \"atLeast\" gate needs its inputs in \"of\""
    unless k ≤ args.size do
      throw s!"top: \"atLeast\": {k} is more than the {args.size} inputs"
    let ts ← args.mapM (parseFaultTree n)
    return .vote k (ts.foldr .cons .nil)
  throw s!"top: expected {"{"}\"event\": i}, {"{"}\"and\": [...]}, {"{"}\"or\": [...]} or \
    {"{"}\"atLeast\": k, \"of\": [...]}, got {j}"

/-- A checked certificate. -/
structure VerifiedFaultTree where
  /-- The tree. -/
  t : FaultTree
  /-- Ranges of the basic events' probabilities. -/
  p : Nat → Rat × Rat
  /-- Independent basic events? -/
  indep : Bool
  /-- The bound. -/
  limit : Rat
  /-- **Proof**: the computed range is within the bound. -/
  ok : (FaultTree.bounds indep p t).2 ≤ limit
  /-- Names of the basic events. -/
  names : Nat → String
  /-- Whether the certificate claims that no single failure causes the top event. -/
  single : Bool
  /-- **Proof** of that claim, if made. -/
  singleOk : single = true → FaultTree.singlePoints t = []

/-- The single points of failure of a checked tree, in words. -/
def VerifiedFaultTree.singleText (V : VerifiedFaultTree) : String :=
  match FaultTree.singlePoints V.t with
  | [] => "no single failure causes it"
  | l => s!"single points of failure (each causes it alone): \
      {", ".intercalate (l.map V.names)}"

/-- Validate a raw `fault-tree` certificate. -/
def verifyFaultTree (c : FaultTreeLit) : Except String VerifiedFaultTree := do
  unless c.kind = "fault-tree" do throw s!"kind: expected \"fault-tree\", got \"{c.kind}\""
  for e in c.events, k in [0:c.events.size] do
    checkVector s!"events[{k}]" #[e.lo, e.hi] 2
    unless decide (0 ≤ e.lo.toRat ∧ e.lo.toRat ≤ e.hi.toRat ∧ e.hi.toRat ≤ 1) do
      throw s!"event {e.name}: need 0 ≤ lo ≤ hi ≤ 1"
  checkVector "limit" #[c.limit] 1
  let t ← parseFaultTree c.events.size c.top
  let p : Nat → Rat × Rat := fun i =>
    let e := c.events.getD i ⟨"", ⟨0, 1⟩, ⟨1, 1⟩, none⟩
    (e.lo.toRat, e.hi.toRat)
  let b := FaultTree.bounds c.independent p t
  let names : Nat → String := fun i => (c.events.getD i ⟨s!"event {i}", ⟨0, 1⟩, ⟨1, 1⟩, none⟩).name
  let single := c.singleFailure == some true
  let singleOk : Decidable (single = true → FaultTree.singlePoints t = []) := inferInstance
  let .isTrue hs := singleOk
    | throw s!"one failure alone causes the top event: \
        {", ".intercalate ((FaultTree.singlePoints t).map names)}. Fix: give each of these a \
        backup (an AND gate with a second, independent part)"
  if h : b.2 ≤ c.limit.toRat then
    return ⟨t, p, c.independent, c.limit.toRat, h, names, single, hs⟩
  else
    throw s!"the top event's probability may reach {showDecUp b.2 9}, above the limit \
      {showDec c.limit.toRat 9}{if c.independent then "" else
        " (no independence assumed)"}"

/-- `verifyFaultTree` of a certificate's JSON value. -/
def verifyFaultTreeOfJson (j : Json) : Except String VerifiedFaultTree := do
  let c ← fromJson? (α := FaultTreeLit) j
  verifyFaultTree c

/-- Parse a JSON string and `verifyFaultTree` it. -/
def verifyFaultTreeJson (s : String) : Except String VerifiedFaultTree := do
  let j ← Json.parse s
  verifyFaultTreeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreReliabilityFaultTree

open Englib.Run Englib.Cert

/-- Checks `fault-tree` certificates. -/
def checkFaultTree : KindCheck := .json fun j => do
  let V ← verifyFaultTreeOfJson j
  let hi := (FaultTree.bounds V.indep V.p V.t).2
  pure ("probability-bounded",
    s!"  (the top event's probability is at most {showDecUp hi 12}, within the limit \
      {showDec V.limit 12}; {if V.indep then "independent basic events" else
        "no independence assumed"}; {V.singleText}); ",
    ["the tree lists every way the system can fail (no missing event or path)",
      "the probability ranges of the basic events are right, over the same period",
      if V.indep then "the basic events are independent (no common cause)"
      else "nothing (any dependence is covered)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fault-tree", check := checkFaultTree }]

end Englib.Cert.Kinds.CoreReliabilityFaultTree

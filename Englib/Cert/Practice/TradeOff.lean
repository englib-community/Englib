/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.TradeOff
public import Std.Data.HashMap

/-!
# Trade-off certificates (JSON)

A `trade-off` certificate scores several options on the same criteria and claims that no option
beats the chosen one: none is as good on every criterion and better on one.

```json
{ "kind": "trade-off", "chosen": "pump B",
  "criteria": [ { "name": "cost", "unit": "EUR", "better": "lower" },
                { "name": "flow", "unit": "m3/h", "better": "higher" } ],
  "options": [ { "name": "pump A", "values": [{}, {}] },
               { "name": "pump B", "values": [{}, {}] } ] }
```

`better`: `lower` or `higher`. `values`: one per criterion, in the same order.

## Main definitions

* `Cert.TradeOffLit`, `Cert.VerifiedTradeOff`, `Cert.verifyTradeOffJson`.

## Main statements

* `Cert.VerifiedTradeOff.not_beaten`: no option beats the chosen one.

## Tags

certificate, JSON, trade-off, Pareto, decision
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A criterion (raw). -/
structure CriterionLit where
  /-- Its name, such as `cost`. -/
  name : String
  /-- Its unit, if any. -/
  unit : Option String := none
  /-- `lower` or `higher`: which way is better. -/
  better : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- An option (raw). -/
structure OptionLit where
  /-- Its name. -/
  name : String
  /-- Its value for each criterion, in order. -/
  values : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure TradeOffLit where
  /-- Must be `"trade-off"`. -/
  kind : String
  /-- The criteria. -/
  criteria : Array CriterionLit
  /-- The options. -/
  options : Array OptionLit
  /-- The chosen option's name. -/
  chosen : String
  deriving FromJson, ToJson, Repr

/-- A verified trade-off. -/
structure VerifiedTradeOff where
  /-- Number of options. -/
  m : ℕ
  /-- Number of criteria. -/
  k : ℕ
  /-- The values, lower is better (signs changed where higher is better). -/
  v : Fin m → Fin k → ℚ
  /-- The chosen option. -/
  c : Fin m
  /-- For each option, a criterion where the chosen one is better. -/
  wit : Fin m → Option (Fin k)
  /-- **Proof** of the check. -/
  ok : TradeOff.Check v c wit
  /-- The report. -/
  text : String

/-- **No option beats the chosen one**: none is as good on every criterion and better on
one. -/
theorem VerifiedTradeOff.not_beaten (V : VerifiedTradeOff) (o : Fin V.m) :
    ¬ Pareto.Dominates (V.v o) (V.v V.c) :=
  TradeOff.not_beaten V.ok o

/-- How many options or criteria a message names at most. -/
def tradeShown : ℕ := 5

/-- Validate a raw `trade-off` certificate. -/
def verifyTradeOff (c : TradeOffLit) : Except String VerifiedTradeOff := do
  unless c.kind = "trade-off" do throw s!"kind: expected \"trade-off\", got \"{c.kind}\""
  let m := c.options.size
  let k := c.criteria.size
  if hm : m = 0 then throw "options: none given"
  else if hk : k = 0 then throw "criteria: none given"
  else
  let mut sign : Array ℚ := #[]
  for cr in c.criteria do
    match cr.better with
    | "lower" => sign := sign.push 1
    | "higher" => sign := sign.push (-1)
    | b => throw s!"criterion \"{cr.name}\": better must be \"lower\" or \"higher\", not \"{b}\""
  let mut index : Std.HashMap String ℕ := {}
  for o in c.options do
    if index.contains o.name then throw s!"options: \"{o.name}\" is listed twice"
    index := index.insert o.name index.size
    unless o.values.size = k do
      throw s!"option \"{o.name}\": {o.values.size} values for {k} criteria"
    checkVector o.name o.values k
  let some ci := index.get? c.chosen
    | throw s!"chosen: there is no option \"{c.chosen}\""
  let toFin (i : ℕ) : Fin m := if h : i < m then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hm⟩
  let toK (j : ℕ) : Fin k := if h : j < k then ⟨j, h⟩ else ⟨0, Nat.pos_of_ne_zero hk⟩
  let raw (o j : ℕ) : ℚ := ((c.options.getD o default).values.getD j ⟨0, 1⟩).toRat
  let val (o j : ℕ) : ℚ := sign.getD j 1 * raw o j
  let chosen := c.options.getD ci default
  -- for each option: a criterion where the chosen one is better, or none
  let mut witA : Array (Option ℕ) := #[]
  let mut beaten : Array ℕ := #[]
  for o in [0:m] do
    let mut w : Option ℕ := none
    let mut allEq := true
    let mut noWorse := true
    for j in [0:k] do
      if w.isNone && val ci j < val o j then w := some j
      if val ci j != val o j then allEq := false
      if val ci j < val o j then noWorse := false
    witA := witA.push w
    if w.isNone && !allEq && noWorse then beaten := beaten.push o
  let unitOf (j : ℕ) : String :=
    match (c.criteria.getD j default).unit with
    | some u => if u.isEmpty then "" else s!" {u}"
    | none => ""
  unless beaten.isEmpty do
    let b := beaten.getD 0 0
    let bName := (c.options.getD b default).name
    let nums := (List.range k).map fun j =>
      s!"{(c.criteria.getD j default).name} {showShort (raw b j)} vs \
        {showShort (raw ci j)}{unitOf j}"
    let better := ((List.range k).filter fun j => val b j < val ci j).map fun j =>
      (c.criteria.getD j default).name
    let others := beaten.toList.drop 1 |>.map fun o => s!"\"{(c.options.getD o default).name}\""
    let alsoText := if others.isEmpty then "" else
      let more := if others.length > tradeShown then
          s!" (and {others.length - tradeShown} more)" else ""
      s!" It is also beaten by {", ".intercalate (others.take tradeShown)}{more}."
    let cut := if k > tradeShown then ", …" else ""
    throw s!"\"{chosen.name}\" is beaten by \"{bName}\": \"{bName}\" is as good or better on \
      every point ({", ".intercalate (nums.take tradeShown)}{cut}) and better on \
      {" and ".intercalate (better.take tradeShown)}.{alsoText} Fix: choose \"{bName}\", \
      or add the criterion that makes \"{chosen.name}\" the better choice"
  let v : Fin m → Fin k → ℚ := fun o j => val o j
  let wit : Fin m → Option (Fin k) := fun o => (witA.getD o none).map toK
  if h : TradeOff.Check v (toFin ci) wit then
    -- criteria where the chosen one is the best of all (ties count)
    let best := (List.range k).filter fun j =>
      (List.range m).all fun o => decide (val ci j ≤ val o j)
    let bestNames := best.map fun j => (c.criteria.getD j default).name
    let bestText := if bestNames.isEmpty then "it is a compromise: the best on no single point" else
      s!"the best of all on: {", ".intercalate (bestNames.take tradeShown)}"
    pure ⟨m, k, v, toFin ci, wit, h, s!"\"{chosen.name}\" is not beaten: against each of the \
      {m - 1} other options it is better on at least one point (or equal on all); {bestText}"⟩
  else throw "trade-off: the check does not close (a problem in the checker: please report)"

/-- Parse a JSON string and `verifyTradeOff` it. -/
def verifyTradeOffJson (s : String) : Except String VerifiedTradeOff := do
  let j ← Json.parse s
  let c ← fromJson? (α := TradeOffLit) j
  verifyTradeOff c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeTradeOff

open Englib.Run Englib.Cert

/-- Checks `trade-off` certificates. -/
def checkTradeOff : KindCheck := .simple fun contents => do
  let V ← verifyTradeOffJson contents
  pure ("not-beaten", s!"  ({V.text}; ",
    ["each option's values", "no criterion that matters is left out"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "trade-off", check := checkTradeOff }]

end Englib.Cert.Kinds.PracticeTradeOff

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.Budget

/-!
# Budget certificates (JSON)

A `budget` certificate claims that a quantity that adds up (mass, power, heat, cost) stays
within the allocation of every item of a tree of subsystems, and that the parts' allocations
fit within their parent's.

```json
{ "kind": "budget", "quantity": "mass", "unit": "kg",
  "items": [ { "name": "rover", "own": {}, "allocation": {} },
             { "name": "arm", "parent": "rover", "own": {}, "margin": {}, "allocation": {} } ] }
```

Each item has a `name`, the `parent` it belongs to (none for a top item; a parent comes before
its parts), its `own` value (not counting its parts), and may have a `margin` for what is not
yet known (a fraction: `1/5` adds 20%), an `allocation` (the most it may use) and the `total`
the producer computed (then it must match).

## Main definitions

* `Cert.BudgetLit`, `Cert.VerifiedBudget`, `Cert.verifyBudgetJson`.

## Main statements

* `Cert.VerifiedBudget.within`: every item's total is within its allocation.
* `Cert.VerifiedBudget.shares_fit`: the parts' shares fit within the item's allocation.
* `Cert.VerifiedBudget.nothing_missed`: the top totals add up to every own value with margin.

## Tags

certificate, JSON, budget, mass budget, power budget, allocation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One item of a budget (raw, untrusted). -/
structure BudgetItemLit where
  /-- Its name, unique in the budget. -/
  name : String
  /-- The item it belongs to, if any. -/
  parent : Option String := none
  /-- Own value, not counting its parts. -/
  own : RatLit
  /-- Margin for what is not yet known, as a fraction of the own value. -/
  margin : Option RatLit := none
  /-- The most it may use, if limited. -/
  allocation : Option RatLit := none
  /-- The total the producer computed, if given (checked). -/
  total : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure BudgetLit where
  /-- Must be `"budget"`. -/
  kind : String
  /-- What is added up, such as `mass`. -/
  quantity : String
  /-- Its unit, such as `kg`. -/
  unit : String
  /-- The items, each parent before its parts. -/
  items : Array BudgetItemLit
  deriving FromJson, ToJson, Repr

/-- A verified budget certificate. -/
structure VerifiedBudget where
  /-- Number of items. -/
  n : ℕ
  /-- What is added up and its unit. -/
  quantity : String
  /-- Unit. -/
  unit : String
  /-- Names of the items. -/
  names : Fin n → String
  /-- The budget. -/
  data : Budget.Tree n
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **Every item's total is within its allocation.** -/
theorem VerifiedBudget.within (V : VerifiedBudget) {i : Fin V.n} {a : ℚ}
    (h : V.data.alloc i = some a) : V.data.total i ≤ a := Budget.Tree.total_le V.ok h

/-- **The parts' shares (allocation, or total if none) and the own value with margin fit
within the item's allocation.** -/
theorem VerifiedBudget.shares_fit (V : VerifiedBudget) {i : Fin V.n} {a : ℚ}
    (h : V.data.alloc i = some a) : V.data.weight i + V.data.childSum V.data.share i ≤ a :=
  Budget.Tree.shares_le V.ok h

/-- **Nothing counted twice or missed**: the top items' totals add up to every item's own value
with margin. -/
theorem VerifiedBudget.nothing_missed (V : VerifiedBudget) :
    (∑ i, if V.data.parent i = none then V.data.total i else 0) = ∑ i, V.data.weight i :=
  Budget.Tree.top_sum V.ok

/-- How many problems a refusal lists at most. -/
def budgetShown : ℕ := 5

/-- The totals computed from the own values with margin, last item first (a parent comes before
its parts, so each part is complete when added to its parent). -/
def budgetTotals (w : Array ℚ) (par : Array (Option ℕ)) : Array ℚ := Id.run do
  let mut t := w
  for k in [0:w.size] do
    let i := w.size - 1 - k
    if let some p := par.getD i none then
      t := t.modify p (· + t.getD i 0)
  return t

/-- The biggest contributions to item `i`: its parts' totals and its own value, largest first,
in words. -/
def biggestUnder (names : Array String) (par : Array (Option ℕ)) (w t : Array ℚ) (i : ℕ)
    (unit : String) : String :=
  let parts := (List.range names.size).filter (fun j => par.getD j none == some i)
  let cands := (("own", w.getD i 0) :: parts.map fun j => (s!"\"{names.getD j ""}\"", t.getD j 0))
  let best := cands.foldl (fun b x => if b.2 < x.2 then x else b) ("", 0)
  if best.2 = 0 then "" else
    if best.1 = "own" then s!"; most of it is its own value ({showShort best.2} {unit})"
    else s!"; its biggest part is {best.1} ({showShort best.2} {unit})"

/-- Validate a raw `budget` certificate. -/
def verifyBudget (c : BudgetLit) : Except String VerifiedBudget := do
  unless c.kind = "budget" do throw s!"kind: expected \"budget\", got \"{c.kind}\""
  let n := c.items.size
  if n = 0 then throw "items: none given"
  -- names, parents (by index), values
  let mut index : Std.HashMap String ℕ := {}
  let mut par : Array (Option ℕ) := #[]
  for it in c.items, k in [0:n] do
    if index.contains it.name then throw s!"items[{k}]: the name \"{it.name}\" is used twice"
    match it.parent with
    | none => par := par.push none
    | some p => match index.get? p with
      | some q => par := par.push (some q)
      | none =>
        if c.items.any (·.name == p) then
          throw s!"items[{k}] \"{it.name}\": its parent \"{p}\" must come before it"
        else throw s!"items[{k}] \"{it.name}\": there is no item \"{p}\""
    index := index.insert it.name k
    let rs := #[it.own] ++ it.margin.toArray ++ it.allocation.toArray ++ it.total.toArray
    if rs.any (·.den == 0) then throw s!"items[{k}] \"{it.name}\": zero denominator"
    if it.own.toRat < 0 then throw s!"items[{k}] \"{it.name}\": the own value is negative"
    if (it.margin.map (fun m => decide (m.toRat < 0))).getD false then
      throw s!"items[{k}] \"{it.name}\": the margin is negative"
  let names := c.items.map (·.name)
  let w := c.items.map fun it => it.own.toRat * (1 + (it.margin.map (·.toRat)).getD 0)
  let t := budgetTotals w par
  -- totals given must match
  for it in c.items, k in [0:n] do
    if let some g := it.total then
      unless g.toRat = t.getD k 0 do
        throw s!"\"{it.name}\": the total given is {showShort g.toRat} {c.unit}, but its own \
          value and its parts add up to {showShort (t.getD k 0)} {c.unit}"
  -- the shares of the parts of each item: allocation if any, total otherwise
  let share := c.items.mapIdx fun k it => (it.allocation.map (·.toRat)).getD (t.getD k 0)
  let mut sh := Array.replicate n (0 : ℚ)
  for k in [0:n] do
    if let some p := par.getD k none then sh := sh.modify p (· + share.getD k 0)
  -- problems, in the order of the items
  let mut bad : Array String := #[]
  for it in c.items, k in [0:n] do
    if let some a := it.allocation then
      let a := a.toRat
      let tk := t.getD k 0
      if a < tk then
        bad := bad.push s!"\"{it.name}\" uses {showShort tk} {c.unit}, more than its \
          {showShort a} {c.unit}{beyondText tk a}: cut {showShort (tk - a)} {c.unit}\
          {biggestUnder names par w t k c.unit}"
      else if a < w.getD k 0 + sh.getD k 0 then
        let s := w.getD k 0 + sh.getD k 0
        bad := bad.push s!"the shares given to the parts of \"{it.name}\" add up to \
          {showShort s} {c.unit} with its own value, more than its {showShort a} {c.unit}: \
          give them {showShort (s - a)} {c.unit} less"
  unless bad.isEmpty do
    let more := if bad.size > budgetShown then s!" (and {bad.size - budgetShown} more)" else ""
    throw s!"{c.quantity}: {"; ".intercalate (bad.toList.take budgetShown)}{more}"
  -- the exact check
  let parent : Fin n → Option (Fin n) := fun i =>
    match par.getD i none with
    | some p => if h : p < n then some ⟨p, h⟩ else none
    | none => none
  let b : Budget.Tree n :=
    { parent
      own := fun i => (c.items.getD i default).own.toRat
      margin := fun i => ((c.items.getD i default).margin.map (·.toRat)).getD 0
      alloc := fun i => (c.items.getD i default).allocation.map (·.toRat)
      total := fun i => t.getD i 0 }
  if h : b.check = true then
    pure ⟨n, c.quantity, c.unit, fun i => names.getD i "", b, (b.check_iff).1 h⟩
  else throw s!"{c.quantity}: the totals do not add up (a problem in the checker: please report)"

/-- The item that uses the largest share of its allocation, and the room left at the top, in
words. -/
def budgetAdvice (V : VerifiedBudget) : String :=
  let b := V.data
  let used := (List.finRange V.n).filterMap fun i => (b.alloc i).bind fun a =>
    if a ≤ 0 then none else some (i, b.total i / a)
  let tight := match used.foldl (fun m x => match m with
      | some y => if y.2 < x.2 then some x else some y
      | none => some x) none with
    | some (i, r) =>
      s!"; tightest: \"{V.names i}\" uses {showShort (roundSig (r * 100) true)}% of its \
        allocation, {showShort ((b.alloc i).getD 0 - b.total i)} {V.unit} left"
    | none => ""
  let top := (List.finRange V.n).filter (b.parent · = none)
  let tops := ", ".intercalate (top.map fun i =>
    s!"\"{V.names i}\" {showShort (b.total i)} {V.unit}")
  s!"{V.n} items; {V.quantity}: {tops}{tight}"

/-- Parse a JSON string and `verifyBudget` it. -/
def verifyBudgetJson (s : String) : Except String VerifiedBudget := do
  let j ← Json.parse s
  let c ← fromJson? (α := BudgetLit) j
  verifyBudget c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeBudget

open Englib.Run Englib.Cert

/-- Checks `budget` certificates. -/
def checkBudget : KindCheck := .simple fun contents => do
  let V ← verifyBudgetJson contents
  pure ("within-allocation", s!"  ({budgetAdvice V}; ",
    ["own values of the items (weighed, measured or from datasheets)", "margins chosen"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "budget", check := checkBudget }]

end Englib.Cert.Kinds.PracticeBudget

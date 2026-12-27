/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.UncertaintyBudget.Defs

/-!
# Uncertainty-budget certificates (JSON)

An `uncertainty-budget` certificate claims that the expanded uncertainty of a measurement,
`k √(Σ (cᵢ uᵢ)²)`, is at most the uncertainty it needs.

```json
{ "kind": "uncertainty-budget", "quantity": "length", "unit": "mm",
  "coverage": {}, "limit": {},
  "sources": [ { "name": "reference gauge block", "u": {}, "sensitivity": {} } ] }
```

`u` is a standard uncertainty (one standard deviation), in the unit of the source;
`sensitivity` (default 1) converts it to the unit of the result. A *test uncertainty ratio*
rule ("the uncertainty is at most a quarter of the tolerance") is the `limit` tolerance / 4.

## Main definitions

* `Cert.UncertaintyBudgetLit`, `Cert.VerifiedUncertaintyBudget`,
  `Cert.verifyUncertaintyBudgetJson`.

## Main statements

* `Cert.VerifiedUncertaintyBudget.within`: `k √(Σ (cᵢ uᵢ)²) ≤ limit`.

## Tags

certificate, JSON, measurement uncertainty, GUM, calibration
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One source of uncertainty (raw). -/
structure SourceLit where
  /-- What it is. -/
  name : String
  /-- Its standard uncertainty. -/
  u : RatLit
  /-- How much the result moves per unit of this source (default 1). -/
  sensitivity : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure UncertaintyBudgetLit where
  /-- Must be `"uncertainty-budget"`. -/
  kind : String
  /-- What is measured. -/
  quantity : String
  /-- Its unit. -/
  unit : String
  /-- The coverage factor `k` (2 for about 95%). -/
  coverage : RatLit
  /-- The largest expanded uncertainty allowed. -/
  limit : RatLit
  /-- The sources. -/
  sources : Array SourceLit
  deriving FromJson, ToJson, Repr

/-- A verified uncertainty budget. -/
structure VerifiedUncertaintyBudget where
  /-- Number of sources. -/
  n : Nat
  /-- Sensitivities. -/
  c : Fin n → Rat
  /-- Standard uncertainties. -/
  u : Fin n → Rat
  /-- Coverage factor. -/
  k : Rat
  /-- The limit. -/
  limit : Rat
  /-- **Proof** of the check (`UncertaintyBudget.check_of_checkB`). -/
  ok : UncertaintyBudget.checkB c u k limit = true
  /-- Names of the sources. -/
  names : Fin n → String
  /-- Unit of the result. -/
  unit : String

/-- Decimal places of the square roots shown. -/
def sqrtDigits : Nat := 4

/-- A fraction at most `√q` (for `q ≥ 0`), to `sqrtDigits` decimal places. -/
def budgetSqrtDown (q : Rat) : Rat :=
  (Nat.sqrt (q * 10 ^ (2 * sqrtDigits)).floor.toNat : Rat) / 10 ^ sqrtDigits

/-- A fraction at least `√q` (for `q ≥ 0`), to `sqrtDigits` decimal places. -/
def budgetSqrtUp (q : Rat) : Rat :=
  let s := budgetSqrtDown q
  if s ^ 2 = q then s else s + 1 / 10 ^ sqrtDigits

/-- The share of each source in `Σ (cᵢ uᵢ)²`, largest first, in words. -/
def shareText {n : Nat} (c u : Fin n → Rat) (names : Fin n → String) : String :=
  let total := UncertaintyBudget.sumSqL c u
  if total = 0 then "" else
  let xs := (List.finRange n).map fun i => (names i, (c i * u i) ^ 2 / total)
  let top := (xs.mergeSort fun a b => decide (b.2 ≤ a.2)).take 3
  ", ".intercalate (top.map fun (nm, s) => s!"{nm} {showShort (roundSig (s * 100) true)}%")

/-- Validate a raw `uncertainty-budget` certificate. -/
def verifyUncertaintyBudget (c : UncertaintyBudgetLit) :
    Except String VerifiedUncertaintyBudget := do
  unless c.kind = "uncertainty-budget" do
    throw s!"kind: expected \"uncertainty-budget\", got \"{c.kind}\""
  checkVector "data" #[c.coverage, c.limit] 2
  let n := c.sources.size
  if n = 0 then throw "sources: none given"
  for s in c.sources do
    if s.u.den == 0 || (s.sensitivity.map (·.den == 0)).getD false then
      throw s!"{s.name}: zero denominator"
    if s.u.toRat < 0 then throw s!"{s.name}: a standard uncertainty cannot be negative"
  let k := c.coverage.toRat
  let limit := c.limit.toRat
  unless 0 ≤ k ∧ 0 ≤ limit do throw "coverage, limit: must not be negative"
  if k = 0 then throw "coverage: must be positive (with 0, every expanded uncertainty is 0)"
  let cs : Fin n → Rat := fun i => ((c.sources.getD i default).sensitivity.map (·.toRat)).getD 1
  let us : Fin n → Rat := fun i => (c.sources.getD i default).u.toRat
  let names : Fin n → String := fun i => (c.sources.getD i default).name
  if h : UncertaintyBudget.checkB cs us k limit = true then
    pure ⟨n, cs, us, k, limit, h, names, c.unit⟩
  else
    let total := UncertaintyBudget.sumSqL cs us
    let U := k * budgetSqrtUp total
    -- the biggest source, and the standard uncertainty it would need, the others unchanged
    let big := (List.finRange n).foldl (fun b i => match b with
      | some j => if (cs j * us j) ^ 2 < (cs i * us i) ^ 2 then some i else some j
      | none => some i) none
    let fix := match big with
      | none => ""
      | some i =>
        let rest := total - (cs i * us i) ^ 2
        let room := (limit / k) ^ 2 - rest
        if k = 0 then "" else if room ≤ 0 || cs i = 0 then
          s!". Improving {names i} alone is not enough: improve several sources"
        else
          s!". Fix: bring {names i} down to {showShort (budgetSqrtDown (room / cs i ^ 2))} (now \
            {showShort (us i)}), the others as they are"
    throw s!"the expanded uncertainty is {showShort U} {c.unit} (k = {showShort k}), more than \
      the {showShort limit} {c.unit} allowed{beyondText U limit}. Biggest sources: \
      {shareText cs us names}{fix}"

/-- The report: the expanded uncertainty, the room left, and the biggest sources. -/
def uncertaintyAdvice (V : VerifiedUncertaintyBudget) : String :=
  let U := V.k * budgetSqrtUp (UncertaintyBudget.sumSqL V.c V.u)
  s!"expanded uncertainty at most {showShort U} {V.unit} (k = {showShort V.k}), limit \
    {showShort V.limit} {V.unit}; biggest sources: {shareText V.c V.u V.names}"

/-- `verifyUncertaintyBudget` of a certificate's JSON value. -/
def verifyUncertaintyBudgetOfJson (j : Json) : Except String VerifiedUncertaintyBudget := do
  let c ← fromJson? (α := UncertaintyBudgetLit) j
  verifyUncertaintyBudget c

/-- Parse a JSON string and `verifyUncertaintyBudget` it. -/
def verifyUncertaintyBudgetJson (s : String) : Except String VerifiedUncertaintyBudget := do
  let j ← Json.parse s
  verifyUncertaintyBudgetOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeUncertaintyBudget

open Englib.Run Englib.Cert

/-- Checks `uncertainty-budget` certificates. -/
def checkUncertaintyBudget : KindCheck := .json fun j => do
  let V ← verifyUncertaintyBudgetOfJson j
  pure ("uncertainty-within-limit", s!"  ({uncertaintyAdvice V}; ",
    ["every source of uncertainty is listed", "the sources are independent",
      "each standard uncertainty is right (calibration certificates, resolution, ...)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "uncertainty-budget", check := checkUncertaintyBudget }]

end Englib.Cert.Kinds.PracticeUncertaintyBudget

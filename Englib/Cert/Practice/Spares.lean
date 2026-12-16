/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.Spares

/-!
# Spares certificates (JSON)

A `spares` certificate claims that the stocks of spare parts last a period with at least the
chance asked for.

```json
{ "kind": "spares", "timeUnit": "years", "period": {}, "target": {},
  "parts": [ { "name": "pump seal", "inService": 4, "rate": {}, "stock": 2 } ] }
```

`inService`: how many of this part the system uses. `rate`: failures per part per `timeUnit`
(1 / MTBF). `stock`: spares on hand at the start. `target`: the chance asked for, such as 9/10.

## Main definitions

* `Cert.SparesLit`, `Cert.VerifiedSpares`, `Cert.verifySparesJson`.

## Main statements

* `Cert.VerifiedSpares.enough`: the chance that every stock lasts is at least the target.

## Tags

certificate, JSON, spare parts, stock, maintenance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One kind of part (raw). -/
structure SparePartLit where
  /-- Its name. -/
  name : String
  /-- How many the system uses. -/
  inService : ℕ
  /-- Failures per part per time unit. -/
  rate : RatLit
  /-- Spares at the start. -/
  stock : ℕ
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure SparesLit where
  /-- Must be `"spares"`. -/
  kind : String
  /-- Unit of time of `period` and `rate`. -/
  timeUnit : String
  /-- How long the stock must last. -/
  period : RatLit
  /-- The chance asked for, between 0 and 1. -/
  target : RatLit
  /-- The parts. -/
  parts : Array SparePartLit
  deriving FromJson, ToJson, Repr

/-- A verified spares certificate. -/
structure VerifiedSpares where
  /-- Number of kinds of part. -/
  n : ℕ
  /-- Average failures of each in the period. -/
  m : Fin n → ℚ
  /-- Stocks. -/
  s : Fin n → ℕ
  /-- The target. -/
  target : ℚ
  /-- **Proof** of the check. -/
  ok : Spares.Check m s target
  /-- The raw parts, for the report. -/
  raw : Array SparePartLit

/-- **The chance that every stock lasts the period is at least the target.** -/
theorem VerifiedSpares.enough (V : VerifiedSpares) :
    (V.target : ℝ) ≤ ∏ i, Spares.lastChance (V.m i) (V.s i) := Spares.target_le V.ok

/-- The most spares the fix adds before it gives up. -/
def sparesSearch : ℕ := 1000

/-- The product of the chances. -/
def chanceAll (ms : Array ℚ) (ss : Array ℕ) : ℚ :=
  ((List.range ms.size).map fun i => Spares.chanceLo (ms.getD i 0) (ss.getD i 0)).prod

/-- The index of the part with the lowest chance. -/
def weakest (ms : Array ℚ) (ss : Array ℕ) : ℕ :=
  ((List.range ms.size).foldl (fun b i => match b with
    | some j => if Spares.chanceLo (ms.getD i 0) (ss.getD i 0) <
        Spares.chanceLo (ms.getD j 0) (ss.getD j 0) then some i else some j
    | none => some i) none).getD 0

/-- Stocks that pass: one spare at a time added to the weakest part, if found in time. -/
def stocksThatPass (ms : Array ℚ) (ss : Array ℕ) (target : ℚ) : Option (Array ℕ) := Id.run do
  let mut st := ss
  for _ in [0:sparesSearch] do
    if target ≤ chanceAll ms st then return some st
    let i := weakest ms st
    st := st.modify i (· + 1)
  return none

/-- A chance in words, as a percentage rounded down. -/
def chanceText (q : ℚ) : String := s!"{showShort (roundSig (q * 100) false)}%"

/-- Validate a raw `spares` certificate. -/
def verifySpares (c : SparesLit) : Except String VerifiedSpares := do
  unless c.kind = "spares" do throw s!"kind: expected \"spares\", got \"{c.kind}\""
  checkVector "data" #[c.period, c.target] 2
  let n := c.parts.size
  if n = 0 then throw "parts: none given"
  let T := c.period.toRat
  let target := c.target.toRat
  unless 0 ≤ T do throw "period: cannot be negative"
  unless target ≤ 1 do throw "target: a chance is at most 1 (write 95% as 95/100)"
  for p in c.parts do
    checkVector p.name #[p.rate] 1
    unless 0 ≤ p.rate.toRat do throw s!"{p.name}: the failure rate cannot be negative"
  let ms := c.parts.map fun p => p.inService * p.rate.toRat * T
  let ss := c.parts.map (·.stock)
  let m : Fin n → ℚ := fun i => ms.getD i 0
  let s : Fin n → ℕ := fun i => ss.getD i 0
  if h : Spares.Check m s target then
    pure ⟨n, m, s, target, h, c.parts⟩
  else
    let w := c.parts.getD (weakest ms ss) default
    let fix := match stocksThatPass ms ss target with
      | some st =>
        let adds := (List.range n).filterMap fun i =>
          if ss.getD i 0 < st.getD i 0 then
            some s!"{(c.parts.getD i default).name} to {st.getD i 0} (now {ss.getD i 0})"
          else none
        s!". Fix: raise the stock of {", ".intercalate adds}"
      | none => ". No stock found that is large enough: use more reliable parts, or refill \
          during the period"
    throw s!"not enough spares: the chance that every stock lasts {showShort T} {c.timeUnit} is \
      only \
{chanceText (chanceAll ms ss)}, less than the {chanceText target} asked for. The weakest \
      part is {w.name} ({showShort (roundSig (ms.getD (weakest ms ss) 0) true)} failures \
      expected, {w.stock} in stock){fix}"

/-- The report: the chance, the weakest part, and spares that could be dropped. -/
def sparesAdvice (V : VerifiedSpares) : String :=
  let ms := (List.finRange V.n).toArray.map V.m
  let ss := (List.finRange V.n).toArray.map V.s
  let all := chanceAll ms ss
  let w := V.raw.getD (weakest ms ss) default
  let fewer := (List.range V.n).filterMap fun i =>
    if 0 < ss.getD i 0 && decide (V.target ≤ chanceAll ms (ss.modify i (· - 1))) then
      some (V.raw.getD i default).name
    else none
  let f := if fewer.isEmpty then "" else
    s!"; you could keep one spare fewer of any one of these and still pass: \
      {", ".intercalate fewer}"
  s!"enough spares: every stock lasts with a chance of at least {chanceText all} (asked: \
    {chanceText V.target}); the weakest part is {w.name}{f}"

/-- Parse a JSON string and `verifySpares` it. -/
def verifySparesJson (s : String) : Except String VerifiedSpares := do
  let j ← Json.parse s
  let c ← fromJson? (α := SparesLit) j
  verifySpares c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeSpares

open Englib.Run Englib.Cert

/-- Checks `spares` certificates. -/
def checkSpares : KindCheck := .simple fun contents => do
  let V ← verifySparesJson contents
  pure ("spares-enough", s!"  ({sparesAdvice V}; ",
    ["the failure rates (field data or datasheets)", "failures are random, at a steady rate, \
      and independent", "no refill during the period"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "spares", check := checkSpares }]

end Englib.Cert.Kinds.PracticeSpares

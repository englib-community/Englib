/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.Risk.Defs

/-!
# Risk certificates (JSON)

A `risk` certificate claims that the chance of an accident is below a limit.

```json
{ "kind": "risk", "parts": {}, "causes": {}, "limit": {} }
```

## Main definitions

* `Cert.RiskLit`, `Cert.VerifiedRisk`, `Cert.verifyRiskJson`.

## Main statements

* `Cert.VerifiedRisk.accident_le`: what is proved.

## Implementation notes

Parts fail independently: **a common cause must be a part of its own**.

## Tags

certificate, JSON, risk
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RiskLit where
  /-- Must be `"risk"`. -/
  kind : String
  /-- Largest chance that each part fails. -/
  parts : Array RatLit
  /-- Sets of parts that must all fail. -/
  causes : Array (Array Nat)
  /-- Largest allowed chance. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified risk certificate. -/
structure VerifiedRisk where
  /-- Number of parts. -/
  n : Nat
  /-- The study. -/
  data : Risk.ListStudy n
  /-- **Proof** of the check. -/
  ok : data.Check

/-- The chance of the accident as a function of the chance of each part, and the parts by
name (`part 0`, …), for advice (`adviseOk`, `adviseFail`). -/
def riskModel {n : Nat} (p : Risk.ListStudy n) : (Array Rat → Rat) × Array (String × Rat) :=
  (fun xs => ({ p with part := fun i => xs.getD i.val 0 } : Risk.ListStudy n).bound,
    (List.finRange n).toArray.map fun i => (s!"part {i.val}", p.part i))

/-- The cause that adds the most to the chance, in words: its parts and its share. -/
def biggestCause {n : Nat} (p : Risk.ListStudy n) : String :=
  let shares := p.causes.map fun s => (s, (s.map p.part).prod)
  match shares.foldl (fun b x => match b with
      | some y => if y.2 < x.2 then some x else some y
      | none => some x) none with
  | some (s, v) =>
    if p.bound = 0 then "" else
    let ps := ((List.finRange n).filter (· ∈ s)).map fun i => s!"part {i.val}"
    let parts := if ps.length = 1 then s!"{", ".intercalate ps} alone" else
      s!"{" and ".intercalate ps} together"
    s!" The cause that adds the most is the failure of {parts} \
      ({showShort (roundSig (v / p.bound * 100) true)}% of the chance)."
  | none => ""

/-- Validate a raw `risk` certificate. -/
def verifyRisk (c : RiskLit) : Except String VerifiedRisk := do
  unless c.kind = "risk" do throw s!"kind: expected \"risk\", got \"{c.kind}\""
  let n := c.parts.size
  checkVector "parts" c.parts n
  checkVector "limit" #[c.limit] 1
  if c.causes.isEmpty then throw "causes: none given"
  let part (i : Nat) : Except String (Fin n) :=
    if h : i < n then pure ⟨i, h⟩ else throw s!"causes: there is no part {i}"
  let causes ← c.causes.toList.mapM fun s => do pure (← s.toList.mapM part).eraseDups
  let p : Risk.ListStudy n := ⟨fun i => vecEntry c.parts i, causes, c.limit.toRat⟩
  if h : p.Check then pure ⟨n, p, h⟩
  else
    unless decide (∀ i, 0 ≤ p.part i ∧ p.part i ≤ 1) do throw "parts: a chance is not from 0 to 1"
    throw s!"the chance may be {showShort p.bound}, more than {showShort p.limit}\
      {beyondText p.bound p.limit}.{biggestCause p}\
      {(fun (f, xs) => adviseFail f xs p.limit true) (riskModel p)}"

/-- `verifyRisk` of a certificate's JSON value. -/
def verifyRiskOfJson (j : Json) : Except String VerifiedRisk := do
  let c ← fromJson? (α := RiskLit) j
  verifyRisk c

/-- Parse a JSON string and `verifyRisk` it. -/
def verifyRiskJson (s : String) : Except String VerifiedRisk := do
  let j ← Json.parse s
  verifyRiskOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeRisk

open Englib.Run Englib.Cert

/-- Checks `risk` certificates. -/
def checkRisk : KindCheck := .json fun j => do
  let V ← verifyRiskOfJson j
  pure ("below-limit",
    s!"  ({V.n} parts; {(fun (f, xs) => adviseOk f xs V.data.limit true "chance")
      (riskModel V.data)}; ",
    ["chances of the parts", "all causes, independent parts"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "risk", check := checkRisk }]

end Englib.Cert.Kinds.PracticeRisk

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.ErlangB.Defs

/-!
# Erlang certificates (JSON)

An `erlang` certificate claims that a number of lines keeps the share of blocked calls below a
target, for a given traffic.

```json
{ "kind": "erlang", "traffic": {}, "lines": 10, "target": {} }
```

Units: erlangs; the target is a share (for example 1/100).

## Main definitions

* `Cert.ErlangLit`, `Cert.VerifiedErlang`, `Cert.verifyErlangJson`.

## Main statements

* `Cert.VerifiedErlang.enough` (in `Englib.Cert.Communications.ErlangB.Meaning`): **with these
  lines, or any more, the blocking stays below the
  target** (Erlang B).

## Tags

certificate, JSON, Erlang B, call centre, telephone lines
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ErlangLit where
  /-- Must be `"erlang"`. -/
  kind : String
  /-- Offered traffic (erlangs). -/
  traffic : RatLit
  /-- Number of lines. -/
  lines : Nat
  /-- Largest share of blocked calls. -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified Erlang certificate. -/
structure VerifiedErlang where
  /-- Traffic. -/
  E : Rat
  /-- Lines. -/
  n : Nat
  /-- Target. -/
  b : Rat
  /-- **Proof** of the check. -/
  ok : 0 ≤ E ∧ ErlangB.blockingQ E n ≤ b

/-- Smallest number of lines up to `n + 200` that meets the target, if any (a hint only). -/
def erlangHint (E b : Rat) (n : Nat) : Option Nat := Id.run do
  let mut B : Rat := ErlangB.blockingQ E n
  for k in [0:200] do
    let m := n + k
    if B ≤ b then return some m
    B := E * B / ((m : Rat) + 1 + E * B)
  return none

/-- Validate a raw `erlang` certificate. -/
def verifyErlang (c : ErlangLit) : Except String VerifiedErlang := do
  unless c.kind = "erlang" do throw s!"kind: expected \"erlang\", got \"{c.kind}\""
  checkVector "data" #[c.traffic, c.target] 2
  let E := c.traffic.toRat
  let b := c.target.toRat
  let n := c.lines
  if h : 0 ≤ E ∧ ErlangB.blockingQ E n ≤ b then pure ⟨E, n, b, h⟩
  else
    unless decide (0 ≤ E) do throw "traffic: must not be negative"
    let B := ErlangB.blockingQ E n
    let hint := match erlangHint E b n with
      | some m => s!"; {m} lines are enough"
      | none => ""
    throw s!"with {n} lines about {showDec (100 * B) 2} % of the calls are blocked, above the \
      target of {showDec (100 * b) 2} %{hint}"

/-- `verifyErlang` of a certificate's JSON value. -/
def verifyErlangOfJson (j : Json) : Except String VerifiedErlang := do
  let c ← fromJson? (α := ErlangLit) j
  verifyErlang c

/-- Parse a JSON string and `verifyErlang` it. -/
def verifyErlangJson (s : String) : Except String VerifiedErlang := do
  let j ← Json.parse s
  verifyErlangOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsErlangB

open Englib.Run Englib.Cert

/-- Checks `erlang` certificates. -/
def checkErlang : KindCheck := .json fun j => do
  let V ← verifyErlangOfJson j
  pure ("enough-lines",
    s!"  ({V.n} lines; ",
    ["measured traffic in the busy hour"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "erlang", check := checkErlang }]

end Englib.Cert.Kinds.CommunicationsErlangB

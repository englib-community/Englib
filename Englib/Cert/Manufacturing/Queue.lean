/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Queue

/-!
# Queue certificates (JSON)

A `queue` certificate claims that a waiting line with few places loses few customers.

```json
{ "kind": "queue", "arrive": {}, "serve": {}, "places": {}, "lost": {} }
```

## Main definitions

* `Cert.QueueLit`, `Cert.VerifiedQueue`, `Cert.verifyQueueJson`.

## Main statements

* `Cert.VerifiedQueue.lost_le`: what is proved.

## Implementation notes

One server, random arrivals and services, steady state.

## Tags

certificate, JSON, queue
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure QueueLit where
  /-- Must be `"queue"`. -/
  kind : String
  /-- Largest arrival rate. -/
  arrive : RatLit
  /-- Smallest service rate. -/
  serve : RatLit
  /-- Places, the one being served included. -/
  places : Nat
  /-- Largest allowed share of customers lost. -/
  lost : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified queue certificate. -/
structure VerifiedQueue where
  /-- The data. -/
  data : Queue.Line
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The share of customers lost is at most the limit.** -/
theorem VerifiedQueue.lost_le (V : VerifiedQueue) {l m : ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ l)
    (hl : l ≤ V.data.arrive) (hm : (V.data.serve : ℝ) ≤ m)
    (hp : Queue.IsSteady l m V.data.places p) : p V.data.places ≤ V.data.lost :=
  Queue.Line.lost_le V.ok h0 hl hm hp

/-- How many extra places the checker tries when it looks for a fix. -/
def queueSearch : ℕ := 1000

/-- Validate a raw `queue` certificate. -/
def verifyQueue (c : QueueLit) : Except String VerifiedQueue := do
  unless c.kind = "queue" do throw s!"kind: expected \"queue\", got \"{c.kind}\""
  checkVector "data" #[c.arrive, c.serve, c.lost] 3
  let p : Queue.Line := ⟨c.arrive.toRat, c.serve.toRat, c.places, c.lost.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 ≤ p.arrive ∧ 0 < p.serve) do throw "data: a rate has the wrong sign"
    let more := (List.range queueSearch).find? fun k =>
      decide ({ p with places := p.places + k + 1 } : Queue.Line).Check
    let fix := match more with
      | some k => s!". Fix: {p.places + k + 1} places instead of {p.places}"
      | none => s!". More places do not help enough (tried up to {p.places + queueSearch}): \
        serve faster"
    throw s!"the share lost is {showShort p.share}, more than {showShort p.lost}\
      {beyondText p.share p.lost}{fix}"

/-- Parse a JSON string and `verifyQueue` it. -/
def verifyQueueJson (s : String) : Except String VerifiedQueue := do
  let j ← Json.parse s
  let c ← fromJson? (α := QueueLit) j
  verifyQueue c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingQueue

open Lean Englib.Cert

/-- Checks `queue` certificates. -/
def checkQueue : KindCheck := .custom fun kind contents report => do
  match verifyQueueJson contents with
  | .ok V =>
    let evidence := ["rates, random arrivals and services"]
    report true [("kind", kind), ("verdict", "few-lost"), ("evidenceNeeded", toJson evidence)]
      (s!"  (share lost at most {V.data.lost}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "queue", check := checkQueue }]

end Englib.Cert.Kinds.ManufacturingQueue

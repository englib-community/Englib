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

open Englib.Run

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
    -- The smallest number of places that is enough, by the recurrence `r_K = r_{K-1} / ρ + 1`
    -- for `r_K = 1 / share` with `K` places (one step per place, instead of a sum of powers
    -- each time); the place count found is confirmed with the exact check.
    let ρ := p.load
    let more : Option ℕ := if ρ = 0 then none else Id.run do
      let mut r : ℚ := 1
      for _ in [0:p.places] do r := r / ρ + 1
      for k in [0:queueSearch] do
        r := r / ρ + 1
        if p.lost * r ≥ 1 then
          return if decide ({ p with places := p.places + k + 1 } : Queue.Line).Check then
            some k else none
      return none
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

open Englib.Run Englib.Cert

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

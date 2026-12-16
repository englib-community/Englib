/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Queue

/-!
# Queue delay certificates (JSON)

A `queue-delay` certificate claims that packets wait at most a mean time in a single-server queue,
and so with any less traffic (`Englib.Communications.Queue`, M/M/1): the mean time in the system is
`1 / (μ − λ)`, and Little's law gives the number in the system.

```json
{ "kind": "queue-delay", "arrival": {...}, "service": {...}, "maxDelay": {...} }
```

Units: packets per second, seconds.

## Main definitions

* `Cert.QueueDelayLit`, `Cert.VerifiedQueueDelay`, `Cert.verifyQueueDelayJson`.

## Main statements

* `Cert.VerifiedQueueDelay.delay_le`: **packets wait at most the time claimed**.

## Tags

certificate, JSON, queueing, M/M/1, delay
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure QueueDelayLit where
  /-- Must be `"queue-delay"`. -/
  kind : String
  /-- Arrival rate. -/
  arrival : RatLit
  /-- Service rate. -/
  service : RatLit
  /-- Largest mean time claimed. -/
  maxDelay : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ λ < μ` and the mean time at most the claim. -/
def QueueDelayCheck (l mu W : ℚ) : Prop :=
  0 ≤ l ∧ l < mu ∧ Queue.delay l mu ≤ W

instance (l mu W : ℚ) : Decidable (QueueDelayCheck l mu W) := by
  unfold QueueDelayCheck; infer_instance

/-- A verified `queue-delay` certificate. -/
structure VerifiedQueueDelay where
  /-- Arrival rate. -/
  l : ℚ
  /-- Service rate. -/
  mu : ℚ
  /-- Largest mean time claimed. -/
  W : ℚ
  /-- **Proof** of the check. -/
  ok : QueueDelayCheck l mu W

/-- **Packets wait at most the time claimed** with this traffic and any less, and Little's law
holds. -/
theorem VerifiedQueueDelay.delay_le (V : VerifiedQueueDelay) {l' : ℚ} (h : l' ≤ V.l) :
    Queue.delay l' V.mu ≤ V.W ∧ Queue.number V.l V.mu = V.l * Queue.delay V.l V.mu := by
  obtain ⟨h0, h1, hW⟩ := V.ok
  exact ⟨(Queue.delay_mono h h1).trans hW, Queue.little (by linarith) h1⟩

/-- Validate a raw `queue-delay` certificate. -/
def verifyQueueDelay (cert : QueueDelayLit) : Except String VerifiedQueueDelay := do
  unless cert.kind = "queue-delay" do
    throw s!"kind: expected \"queue-delay\", got \"{cert.kind}\""
  checkVector "data" #[cert.arrival, cert.service, cert.maxDelay] 3
  let l := cert.arrival.toRat
  let mu := cert.service.toRat
  let W := cert.maxDelay.toRat
  if hok : QueueDelayCheck l mu W then
    pure ⟨l, mu, W, hok⟩
  else
    unless decide (0 ≤ l) do throw "arrival: must not be negative"
    unless decide (l < mu) do
      throw "service: must be faster than the arrivals, or the queue grows without end"
    throw s!"delay: {showShort (Queue.delay l mu)} s, more than the {showShort W} s claimed"

/-- Parse a JSON string and `verifyQueueDelay` it. -/
def verifyQueueDelayJson (s : String) : Except String VerifiedQueueDelay := do
  let j ← Json.parse s
  let cert ← fromJson? (α := QueueDelayLit) j
  verifyQueueDelay cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsQueueDelay

open Englib.Run Englib.Cert

/-- Checks `queue-delay` certificates. -/
def checkQueueDelay : KindCheck := .simple fun contents => do
  let V ← verifyQueueDelayJson contents
  pure ("delay-ok",
    s!"  ({showShort (Queue.delay V.l V.mu)} s; ",
    ["Poisson arrivals, exponential service, one server and an infinite buffer",
      "a mean: the delays of single packets spread widely around it"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "queue-delay", check := checkQueueDelay }]

end Englib.Cert.Kinds.CommunicationsQueueDelay

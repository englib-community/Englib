/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Window

/-!
# Sliding window certificates (JSON)

A `link-window` certificate claims that a data link with a sliding window of `W` frames is
busy at least a given share of the time (`Englib.Communications.Window`): the share is
`min 1 (W / (1 + 2a))`, with `a` the propagation delay over the time to send one frame:

```json
{ "kind": "link-window", "window": {...}, "propagationDelay": {...}, "frameTime": {...},
  "minUtilization": {...} }
```

Units: frames, s, s, a fraction (1 for a link always busy).

## Main definitions

* `Cert.WindowLit`, `Cert.VerifiedWindow`, `Cert.verifyWindowJson`.

## Main statements

* `Cert.VerifiedWindow.utilization_ge`: **the link is busy at least the share claimed**.

## Tags

certificate, JSON, sliding window, link utilization, bandwidth-delay product
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WindowLit where
  /-- Must be `"link-window"`. -/
  kind : String
  /-- Window (frames). -/
  window : RatLit
  /-- One-way propagation delay (s). -/
  propagationDelay : RatLit
  /-- Time to send one frame (s). -/
  frameTime : RatLit
  /-- Smallest share of the time claimed busy. -/
  minUtilization : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `link-window` certificate. -/
structure VerifiedWindow where
  /-- Window (frames). -/
  W : ℚ
  /-- Propagation delay (s). -/
  tp : ℚ
  /-- Frame time (s). -/
  tf : ℚ
  /-- Share claimed. -/
  u : ℚ
  /-- **Checked**: data. -/
  hdata : 0 ≤ tp ∧ 0 < tf
  /-- **Checked**: the share is reached. -/
  ok : u ≤ Window.utilization W (tp / tf)

/-- **The link is busy at least the share claimed.** -/
theorem VerifiedWindow.utilization_ge (V : VerifiedWindow) :
    V.u ≤ Window.utilization V.W (V.tp / V.tf) := V.ok

/-- **The link is always busy** when the claim is 1. -/
theorem VerifiedWindow.full (V : VerifiedWindow) (h : V.u = 1) :
    1 + 2 * (V.tp / V.tf) ≤ V.W := by
  have h0 : 0 ≤ V.tp / V.tf := div_nonneg V.hdata.1 V.hdata.2.le
  refine (Window.full_iff h0).1 (le_antisymm (min_le_left _ _) ?_)
  simpa [h] using V.ok

/-- Validate a raw `link-window` certificate. -/
def verifyWindow (c : WindowLit) : Except String VerifiedWindow := do
  unless c.kind = "link-window" do throw s!"kind: expected \"link-window\", got \"{c.kind}\""
  checkVector "data" #[c.window, c.propagationDelay, c.frameTime, c.minUtilization] 4
  let W := c.window.toRat
  let tp := c.propagationDelay.toRat
  let tf := c.frameTime.toRat
  let u := c.minUtilization.toRat
  if h : (0 ≤ tp ∧ 0 < tf) ∧ u ≤ Window.utilization W (tp / tf) then
    pure ⟨W, tp, tf, u, h.1, h.2⟩
  else
    unless decide (0 ≤ tp) do throw "propagationDelay: must not be negative"
    unless decide (0 < tf) do throw "frameTime: must be positive"
    let got := Window.utilization W (tp / tf)
    throw s!"utilization: the link is busy {showShort (got * 100)}% of the time, less than the \
      {showShort (u * 100)}% claimed. A window of {showShort (1 + 2 * (tp / tf))} frames keeps \
      it always busy"

/-- Parse a JSON string and `verifyWindow` it. -/
def verifyWindowJson (s : String) : Except String VerifiedWindow := do
  let j ← Json.parse s
  let c ← fromJson? (α := WindowLit) j
  verifyWindow c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsWindow

open Englib.Run Englib.Cert

/-- Checks `link-window` certificates. -/
def checkWindow : KindCheck := .simple fun contents => do
  let V ← verifyWindowJson contents
  pure ("window-ok",
    s!"  (busy {showShort (Window.utilization V.W (V.tp / V.tf) * 100)}% of the time, " ++
      s!"{showShort (V.u * 100)}% claimed; ",
    ["no errors and no retransmissions; acknowledgements of negligible size",
      "propagation delay and frame time of the link"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "link-window", check := checkWindow }]

end Englib.Cert.Kinds.CommunicationsWindow

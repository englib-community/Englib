/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.SlidingMode

/-!
# Sliding-mode certificates (JSON)

A `sliding-mode` certificate claims that a sliding-mode design (`Englib.Control.SlidingMode`)
with switching gain `k`, margin `η`, boundary layer `φ` and surface slope `λ`, facing a model
error at most `F`, brings the sliding variable into the layer by `reach` and keeps the
tracking error within `peak`, from initial bounds `s0` and `e0`.

```json
{ "kind": "sliding-mode", "F": {...}, "eta": {...}, "k": {...}, "phi": {...},
  "lambda": {...}, "s0": {...}, "e0": {...}, "reach": {...}, "peak": {...} }
```

## Main definitions

* `Cert.SlidingModeLit`, `Cert.VerifiedSlidingMode`, `Cert.verifySlidingMode`,
  `Cert.verifySlidingModeJson`.

## Main statements

* `Cert.VerifiedSlidingMode.reach_le`, `Cert.VerifiedSlidingMode.error_le`.

## Tags

certificate, sliding mode, robust control, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) sliding-mode certificate. -/
structure SlidingModeLit where
  /-- `"sliding-mode"`. -/
  kind : String
  /-- Bound on the model error `|d|`. -/
  F : RatLit
  /-- Reaching margin `η > 0`. -/
  eta : RatLit
  /-- Switching gain `k`. -/
  k : RatLit
  /-- Boundary layer `φ ≥ 0`. -/
  phi : RatLit
  /-- Surface slope `λ > 0` in `s = ė + λ e`. -/
  lambda : RatLit
  /-- Bound on the initial `|s(0)|`. -/
  s0 : RatLit
  /-- Bound on the initial `|e(0)|`. -/
  e0 : RatLit
  /-- Claimed time by which `|s| ≤ φ`. -/
  reach : RatLit
  /-- Claimed bound on the tracking error `|e|`. -/
  peak : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified sliding-mode design. -/
structure VerifiedSlidingMode where
  /-- The design. -/
  D : SlidingMode.Design
  /-- **Proof** of validity. -/
  valid : D.Valid

/-- For every model error `|d| ≤ F` and switching term with `s c ≥ k |s|` outside the layer, the
sliding variable is within the layer from `reach` on. -/
theorem VerifiedSlidingMode.reach_le (V : VerifiedSlidingMode) {s d c : ℝ → ℝ}
    (hs : ∀ τ, HasDerivAt s (d τ - c τ) τ) (hd : ∀ τ, |d τ| ≤ V.D.F)
    (hc : ∀ τ, (V.D.phi : ℝ) ≤ |s τ| → V.D.k * |s τ| ≤ s τ * c τ) (h0 : |s 0| ≤ V.D.s0)
    {t : ℝ} (ht : (V.D.reach : ℝ) ≤ t) : |s t| ≤ V.D.phi :=
  V.valid.reach_le hs hd hc h0 ht

/-- Under the same hypotheses, with `s = ė + λ e` and `|e(0)| ≤ e0`, `|e(t)| ≤ peak` for all
`t ≥ 0`. -/
theorem VerifiedSlidingMode.error_le (V : VerifiedSlidingMode) {s d c e : ℝ → ℝ}
    (hs : ∀ τ, HasDerivAt s (d τ - c τ) τ) (hd : ∀ τ, |d τ| ≤ V.D.F)
    (hc : ∀ τ, (V.D.phi : ℝ) ≤ |s τ| → V.D.k * |s τ| ≤ s τ * c τ) (h0 : |s 0| ≤ V.D.s0)
    (he : ∀ τ, HasDerivAt e (s τ - V.D.lam * e τ) τ) (he0 : |e 0| ≤ V.D.e0) {t : ℝ}
    (ht : 0 ≤ t) : |e t| ≤ V.D.peak :=
  V.valid.error_le hs hd hc h0 he he0 ht

/-- Validate a raw sliding-mode certificate, naming the first condition that fails. -/
def verifySlidingMode (c : SlidingModeLit) : Except String VerifiedSlidingMode := do
  unless c.kind = "sliding-mode" do
    throw s!"kind: expected \"sliding-mode\", got \"{c.kind}\""
  for (name, x) in [("F", c.F), ("eta", c.eta), ("k", c.k), ("phi", c.phi),
      ("lambda", c.lambda), ("s0", c.s0), ("e0", c.e0), ("reach", c.reach), ("peak", c.peak)] do
    if x.den = 0 then throw s!"{name}: zero denominator"
  let D : SlidingMode.Design := ⟨c.F.toRat, c.eta.toRat, c.k.toRat, c.phi.toRat,
    c.lambda.toRat, c.s0.toRat, c.e0.toRat, c.reach.toRat, c.peak.toRat⟩
  let t := exactText
  unless decide (0 ≤ D.F) do throw "F (the bound on the model error) must be ≥ 0"
  unless decide (0 < D.eta) do throw "eta (the reaching margin) must be > 0"
  unless decide (0 ≤ D.phi) do throw "phi (the boundary layer) must be ≥ 0"
  unless decide (0 < D.lam) do throw "lambda (the surface slope) must be > 0"
  unless decide (0 ≤ D.s0 ∧ 0 ≤ D.e0 ∧ 0 ≤ D.reach) do
    throw "s0, e0 and reach must be ≥ 0"
  unless decide (D.F + D.eta ≤ D.k) do
    throw s!"the switching gain is too small to dominate the model error: k = {t D.k} but \
      F + eta = {t (D.F + D.eta)} is needed"
  unless decide (D.s0 - D.phi ≤ D.eta * D.reach) do
    throw s!"the claimed reaching time is too short: from |s| ≤ {t D.s0}, falling at rate \
      {t D.eta}, the layer {t D.phi} is guaranteed only after {t ((D.s0 - D.phi) / D.eta)}, \
      not {t D.reach}"
  unless decide (D.e0 ≤ D.peak ∧ max D.s0 D.phi ≤ D.lam * D.peak) do
    throw s!"the claimed peak error {t D.peak} is too small: the guaranteed bound is \
      max(e0, max(s0, phi)/lambda) = {t (max D.e0 (max D.s0 D.phi / D.lam))}"
  if h : D.Valid then pure ⟨D, h⟩
  else throw "certificate invalid (internal)"

/-- Parse a JSON string and `verifySlidingMode` it. -/
def verifySlidingModeJson (s : String) : Except String VerifiedSlidingMode := do
  verifySlidingMode (← fromJson? (α := SlidingModeLit) (← Json.parse s))

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlSlidingMode

open Englib.Run Englib.Cert

/-- Checks `sliding-mode` certificates. -/
def checkSlidingMode : KindCheck := .simple fun contents => do
  let V ← verifySlidingModeJson contents
  let t := exactText
  pure ("robust-tracking",
    s!"  (for every model error |d| ≤ {t V.D.F}: the sliding variable is within the layer \
      {t V.D.phi} from t = {t V.D.reach} on, and the tracking error never exceeds \
      {t V.D.peak}, then tends to within phi/lambda = {t (V.D.phi / V.D.lam)}; ",
    ["the model error stays within F (the model of the plant and the bound on the load)",
      "the switching term delivers s·c ≥ k·|s| outside the layer, so the command is not \
        saturated by the actuator",
      "continuous time: the sampling of a digital controller and measurement noise are not \
        modelled"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sliding-mode", check := checkSlidingMode,
    help :=
      "  kind = sliding-mode: a sliding-mode design reaches its boundary layer in time and" ++
      " keeps\n" ++
      "                          the tracking error within a bound, for every bounded load\n" }]

end Englib.Cert.Kinds.ControlSlidingMode

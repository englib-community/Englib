/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Tunneling
public import Englib.Core.Elementary.Exp

/-!
# Tunnel current certificates (JSON)

A `tunnel-current` certificate claims that the current across a gap (a scanning tunnelling
microscope, a thin insulator) is at most a given value, and so across any wider gap
(`Englib.Nanotechnology.Tunneling`): it falls as `I₀ e^(−2κd)`. The checker bounds the exponential
exactly.

```json
{ "kind": "tunnel-current", "prefactor": {...}, "decay": {...}, "gap": {...}, "maxCurrent": {...}
  }
```

Units: one current unit; 1/nm for `κ` and nm for the gap (or any consistent pair).

## Main definitions

* `Cert.TunnelCurrentLit`, `Cert.VerifiedTunnelCurrent`, `Cert.verifyTunnelCurrentJson`.

## Main statements

* `Cert.VerifiedTunnelCurrent.current_le`: **the current is at most the claim**, across this gap
  and any wider one.

## Tags

certificate, JSON, tunnelling, STM, leakage current
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TunnelCurrentLit where
  /-- Must be `"tunnel-current"`. -/
  kind : String
  /-- Current at zero gap `I₀`. -/
  prefactor : RatLit
  /-- Decay constant `κ`. -/
  decay : RatLit
  /-- Width of the gap. -/
  gap : RatLit
  /-- Largest current claimed. -/
  maxCurrent : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and an upper bound of `I₀ e^(−2κd)` at most the claim. -/
def TunnelCurrentCheck (I0 kappa d Imax : ℚ) : Prop :=
  0 ≤ I0 ∧ 0 ≤ kappa ∧ I0 * ExpBounds.expHi (-(2 * kappa * d)) ≤ Imax

instance (I0 kappa d Imax : ℚ) : Decidable (TunnelCurrentCheck I0 kappa d Imax) := by
  unfold TunnelCurrentCheck; infer_instance

/-- A verified `tunnel-current` certificate. -/
structure VerifiedTunnelCurrent where
  /-- Current at zero gap `I₀`. -/
  I0 : ℚ
  /-- Decay constant `κ`. -/
  kappa : ℚ
  /-- Width of the gap. -/
  d : ℚ
  /-- Largest current claimed. -/
  Imax : ℚ
  /-- **Proof** of the check. -/
  ok : TunnelCurrentCheck I0 kappa d Imax

/-- **The current is at most the claim**, across this gap and any wider one. -/
theorem VerifiedTunnelCurrent.current_le (V : VerifiedTunnelCurrent) {e : ℝ} (h : (V.d : ℝ) ≤ e) :
    Tunneling.current V.I0 V.kappa e ≤ V.Imax := by
  obtain ⟨hI, hk, hc⟩ := V.ok
  have hI' : (0 : ℝ) ≤ V.I0 := by exact_mod_cast hI
  have hk' : (0 : ℝ) ≤ V.kappa := by exact_mod_cast hk
  have e1 := ExpBounds.le_expHi (-(2 * V.kappa * V.d))
  have hc' : ((V.I0 * ExpBounds.expHi (-(2 * V.kappa * V.d)) : ℚ) : ℝ) ≤ (V.Imax : ℝ) := by
    exact_mod_cast hc
  push_cast at e1 hc'
  refine le_trans (Tunneling.current_anti hI' hk' h) ?_
  unfold Tunneling.current
  exact le_trans (mul_le_mul_of_nonneg_left e1 hI') hc'

/-- Validate a raw `tunnel-current` certificate. -/
def verifyTunnelCurrent (cert : TunnelCurrentLit) : Except String VerifiedTunnelCurrent := do
  unless cert.kind = "tunnel-current" do
    throw s!"kind: expected \"tunnel-current\", got \"{cert.kind}\""
  checkVector "data" #[cert.prefactor, cert.decay, cert.gap, cert.maxCurrent] 4
  let I0 := cert.prefactor.toRat
  let kappa := cert.decay.toRat
  let d := cert.gap.toRat
  let Imax := cert.maxCurrent.toRat
  if hok : TunnelCurrentCheck I0 kappa d Imax then
    pure ⟨I0, kappa, d, Imax, hok⟩
  else
    unless decide (0 ≤ I0 ∧ 0 ≤ kappa) do throw "prefactor, decay: must not be negative"
    let got := I0 * ExpBounds.expLo (-(2 * kappa * d))
    throw s!"current: at least {showShort got} across {showShort d}, above the {showShort Imax} \
      claimed. Each extra 1/(2κ) of gap divides it by e"

/-- Parse a JSON string and `verifyTunnelCurrent` it. -/
def verifyTunnelCurrentJson (s : String) : Except String VerifiedTunnelCurrent := do
  let j ← Json.parse s
  let cert ← fromJson? (α := TunnelCurrentLit) j
  verifyTunnelCurrent cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyTunnelCurrent

open Englib.Run Englib.Cert

/-- Checks `tunnel-current` certificates. -/
def checkTunnelCurrent : KindCheck := .simple fun contents => do
  let V ← verifyTunnelCurrentJson contents
  pure ("current-ok",
    s!"  (at most {showShort (V.I0 * ExpBounds.expHi (-(2 * V.kappa * V.d)))}; ",
    ["a rectangular barrier with one decay constant; image forces and bias change it",
      "I0 fitted to measurements at known gaps"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tunnel-current", check := checkTunnelCurrent }]

end Englib.Cert.Kinds.NanotechnologyTunnelCurrent

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Reactor
public import Englib.Core.Elementary.Exp

/-!
# Reactor conversion certificates (JSON)

A `reactor-conversion` certificate claims that a reactor converts at least a share of a reactant
that disappears by a first order reaction (`Englib.Chemical.Reactor`): stirred tanks in a row,
or a tube (plug flow):

```json
{ "kind": "reactor-conversion", "reactor": "tanks", "tanks": 3, "rateConstant": {...},
  "residenceTime": {...}, "minConversion": {...} }
```

`reactor` is `"tanks"` (with the number of equal `tanks`, 1 by default) or `"plug"`; the rate
constant in 1/s, the total residence time in s, the conversion as a fraction (0.9 for 90%).

## Main definitions

* `Cert.ReactorLit`, `Cert.VerifiedReactor`, `Cert.verifyReactorJson`.

## Main statements

* `Cert.VerifiedReactor.tanks_le`: **the tanks leave at most `1 − X` of the reactant**.
* `Cert.VerifiedReactor.plug_le`: **so does the tube**, for every concentration profile that
  obeys the first order law.

## Tags

certificate, JSON, reactor, conversion, stirred tank, plug flow
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ReactorLit where
  /-- Must be `"reactor-conversion"`. -/
  kind : String
  /-- `"tanks"` or `"plug"`. -/
  reactor : String
  /-- Number of equal tanks in a row (for `"tanks"`). -/
  tanks : Nat := 1
  /-- Rate constant (1/s). -/
  rateConstant : RatLit
  /-- Total residence time (s). -/
  residenceTime : RatLit
  /-- Smallest conversion claimed (a fraction). -/
  minConversion : RatLit
  deriving ToJson, Repr

instance : FromJson ReactorLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", reactor := ← j.getObjValAs? _ "reactor",
           tanks := ← getOpt j "tanks" 1, rateConstant := ← j.getObjValAs? _ "rateConstant",
           residenceTime := ← j.getObjValAs? _ "residenceTime",
           minConversion := ← j.getObjValAs? _ "minConversion" }

/-- The share left by `n` equal tanks in a row, exactly. -/
def tanksLeft (n : ℕ) (k τ : ℚ) : ℚ := 1 / (1 + k * τ / n) ^ n

/-- An upper bound of the share left by a tube, `exp(−k τ)`. -/
def plugLeft (k τ : ℚ) : ℚ := ExpBounds.expHi (-(k * τ))

/-- The share left by the reactor (an upper bound for the tube). -/
def reactorLeft (plug : Bool) (n : ℕ) (k τ : ℚ) : ℚ :=
  if plug then plugLeft k τ else tanksLeft n k τ

/-- A verified `reactor-conversion` certificate. -/
structure VerifiedReactor where
  /-- A tube (`true`) or tanks (`false`). -/
  plug : Bool
  /-- Number of tanks. -/
  n : ℕ
  /-- Rate constant (1/s). -/
  k : ℚ
  /-- Residence time (s). -/
  τ : ℚ
  /-- Conversion claimed. -/
  X : ℚ
  /-- **Checked**: data. -/
  hdata : 0 < n ∧ 0 ≤ k ∧ 0 ≤ τ
  /-- **Checked**: the share left is at most `1 − X`. -/
  ok : reactorLeft plug n k τ ≤ 1 - X

/-- **The tanks leave at most `1 − X` of the reactant** (outlet over inlet concentration). -/
theorem VerifiedReactor.tanks_le (V : VerifiedReactor) (h : V.plug = false) :
    Reactor.tanks V.n 1 V.k V.τ ≤ 1 - V.X := by
  have := V.ok
  simp only [reactorLeft, h, Bool.false_eq_true, ite_false, tanksLeft] at this
  have c : (((1 / (1 + V.k * V.τ / V.n) ^ V.n : ℚ)) : ℝ) ≤ ((1 - V.X : ℚ) : ℝ) := by
    exact_mod_cast this
  push_cast at c
  simpa [Reactor.tanks] using c

/-- **The tube leaves at most `1 − X` of the reactant**: every concentration `c` along the tube
that obeys the first order law, with `c 0 ≥ 0` at the inlet, has `c τ ≤ (1 − X) c 0`. -/
theorem VerifiedReactor.plug_le (V : VerifiedReactor) (h : V.plug = true) {c : ℝ → ℝ}
    (hc : Reactor.IsPlug V.k c) (h0 : 0 ≤ c 0) : c V.τ ≤ (1 - V.X) * c 0 := by
  have := V.ok
  simp only [reactorLeft, h, ite_true, plugLeft] at this
  have e := ExpBounds.le_expHi (-(V.k * V.τ))
  have b : Real.exp (-((V.k : ℝ) * V.τ)) ≤ 1 - V.X := by
    have c' : ((ExpBounds.expHi (-(V.k * V.τ)) : ℚ) : ℝ) ≤ ((1 - V.X : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at e c'
    linarith
  rw [hc.eq V.τ, mul_comm (1 - (V.X : ℝ))]
  exact mul_le_mul_of_nonneg_left b h0

/-- Validate a raw `reactor-conversion` certificate. -/
def verifyReactor (c : ReactorLit) : Except String VerifiedReactor := do
  unless c.kind = "reactor-conversion" do
    throw s!"kind: expected \"reactor-conversion\", got \"{c.kind}\""
  checkVector "data" #[c.rateConstant, c.residenceTime, c.minConversion] 3
  let plug ← match c.reactor with
    | "plug" => pure true
    | "tanks" => pure false
    | other => throw s!"reactor: expected \"tanks\" or \"plug\", got \"{other}\""
  let n := c.tanks
  let k := c.rateConstant.toRat
  let τ := c.residenceTime.toRat
  let X := c.minConversion.toRat
  if h : (0 < n ∧ 0 ≤ k ∧ 0 ≤ τ) ∧ reactorLeft plug n k τ ≤ 1 - X then
    pure ⟨plug, n, k, τ, X, h.1, h.2⟩
  else
    unless decide (0 < n) do throw "tanks: at least one tank"
    unless decide (0 ≤ k ∧ 0 ≤ τ) do throw "rateConstant, residenceTime: must not be negative"
    let conv := 1 - reactorLeft plug n k τ
    let what := if plug then "the tube" else if n = 1 then "the tank" else s!"the {n} tanks"
    throw s!"conversion: only {showShort (conv * 100)}% is shown converted by {what}, less than \
      the {showShort (X * 100)}% claimed. A longer residence time, {if plug then "" else
        "more tanks in a row, "}or a faster reaction (warmer) converts more"

/-- Parse a JSON string and `verifyReactor` it. -/
def verifyReactorJson (s : String) : Except String VerifiedReactor := do
  let j ← Json.parse s
  let c ← fromJson? (α := ReactorLit) j
  verifyReactor c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalReactor

open Englib.Run Englib.Cert

/-- Checks `reactor-conversion` certificates. -/
def checkReactor : KindCheck := .simple fun contents => do
  let V ← verifyReactorJson contents
  let conv := 1 - reactorLeft V.plug V.n V.k V.τ
  pure ("conversion-ok",
    s!"  (at least {showShort (conv * 100)}% converted, {showShort (V.X * 100)}% claimed; ",
    ["one first order reaction, constant temperature and density, steady state",
      "perfect mixing in each tank, none along the tube",
      "the rate constant at the operating temperature, from tests"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "reactor-conversion", check := checkReactor }]

end Englib.Cert.Kinds.ChemicalReactor

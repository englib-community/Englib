/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.Divider.Defs
public import Englib.Electronics.ESeries.Defs

/-!
# Divider certificates (JSON)

A `divider` certificate claims that the output of a voltage divider stays in a window for every
value of the two resistors within their tolerances (worst case).

```json
{ "kind": "divider", "supply": {}, "r1Low": {}, "r1High": {}, "r2Low": {}, "r2High": {},
  "low": {}, "high": {} }
```

Units: V and Ω. `r1Low` to `r1High` and `r2Low` to `r2High` are the ranges of the resistors.

Optional: `"series": "E24"` (E6, E12, E24, E48 or E96) says the resistors are bought from that
series. Then the middle of each range should be a value of the series: if not, the report
warns, or refuses with `"strict": true`. A refusal then proposes a value of the series, with
the series' usual tolerance, that brings the output into the window.

## Main definitions

* `Cert.DividerLit`, `Cert.VerifiedDivider`, `Cert.verifyDividerJson`.

## Main statements

* `Cert.VerifiedDivider.within` (in `Englib.Cert.Electronics.Divider.Meaning`): **for any
  resistances in their ranges, the output is in the
  window**.

## Tags

certificate, JSON, voltage divider, tolerance, worst case
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DividerLit where
  /-- Must be `"divider"`. -/
  kind : String
  /-- Supply (V). -/
  supply : RatLit
  /-- Lowest top resistor (Ω). -/
  r1Low : RatLit
  /-- Highest top resistor (Ω). -/
  r1High : RatLit
  /-- Lowest bottom resistor (Ω). -/
  r2Low : RatLit
  /-- Highest bottom resistor (Ω). -/
  r2High : RatLit
  /-- Lowest output allowed (V). -/
  low : RatLit
  /-- Highest output allowed (V). -/
  high : RatLit
  /-- The series the resistors are bought from (`E6`, …, `E96`), if any. -/
  series : Option String := none
  /-- Refuse resistors outside the series (default: only warn). -/
  strict : Option Bool := none
  deriving FromJson, ToJson, Repr

/-- A verified `divider` certificate. -/
structure VerifiedDivider where
  /-- Supply (V). -/
  Vs : Rat
  /-- Lowest top resistor (Ω). -/
  a₁ : Rat
  /-- Highest top resistor (Ω). -/
  b₁ : Rat
  /-- Lowest bottom resistor (Ω). -/
  a₂ : Rat
  /-- Highest bottom resistor (Ω). -/
  b₂ : Rat
  /-- Lowest output allowed (V). -/
  lo : Rat
  /-- Highest output allowed (V). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : 0 ≤ Vs ∧ 0 < a₁ ∧ 0 < a₂ ∧ lo ≤ Divider.outQ Vs b₁ a₂ ∧ Divider.outQ Vs a₁ b₂ ≤ hi
  /-- **Proof** that neither range of resistance is empty: with the ends the wrong way round, a
  claim about every value between them would say nothing. -/
  ranges : a₁ ≤ b₁ ∧ a₂ ≤ b₂

/-- How far from today's resistors a proposed part may be: a factor of 10 up or down. -/
def seriesReach : Rat := 10

/-- The series named in the certificate: none if not given, an error if unknown. -/
def dividerSeries (c : DividerLit) : Except String (Option ESeries) :=
  match c.series with
  | none => pure none
  | some s => match ESeries.ofName? s with
    | some e => pure (some e)
    | none => throw s!"series: \"{s}\" is not one of E6, E12, E24, E48, E96"

/-- The value of the series nearest to `v`, below and above (`none` past the catalog's ends). -/
def seriesNeighbours (e : ESeries) (v : Rat) : Option (String × Rat) × Option (String × Rat) :=
  let items := (ESeries.resistors e).items
  (items.reverse.find? (·.2 ≤ v), items.find? (v ≤ ·.2))

/-- A resistance written with its unit: `470 Ω`, `5 kΩ`, `1.2 MΩ`. -/
def ohmsText (v : Rat) : String :=
  if v < 1000 then s!"{showShort v} Ω" else if v < 1000000 then s!"{showShort (v / 1000)} kΩ"
  else s!"{showShort (v / 1000000)} MΩ"

/-- Whether the resistor of range `a` to `b` is a part of series `e`: `none` if it is, or the
words that say why not. The part is the middle of the range. -/
def offSeries (e : ESeries) (who : String) (a b : Rat) : Option String :=
  let v := (a + b) / 2
  if ((ESeries.resistors e).items.any (·.2 == v)) then none else
  let near := match seriesNeighbours e v with
    | (some l, some h) => s!" (nearest: {l.1} or {h.1})"
    | (some l, none) => s!" (nearest: {l.1})"
    | (none, some h) => s!" (nearest: {h.1})"
    | (none, none) => ""
  some s!"{who} = {ohmsText v} is not an {e.name} value{near}"

/-- What the certificate's series says of its two resistors: `""` if no series is given or both
are in it, a warning otherwise; an error in strict mode. -/
def dividerSeriesNote (c : DividerLit) : Except String String := do
  let some e ← dividerSeries c | pure ""
  let bad := [offSeries e "R1" c.r1Low.toRat c.r1High.toRat,
    offSeries e "R2" c.r2Low.toRat c.r2High.toRat].filterMap id
  if bad.isEmpty then pure s!"R1 and R2 are {e.name} values; "
  else if c.strict = some true then throw s!"{"; ".intercalate bad} (strict mode)"
  else pure s!"warning: {"; ".intercalate bad}; "

/-- How far `v` is from `now`, as a ratio of at least 1. -/
def ratioFrom (now v : Rat) : Rat := if v < now then now / v else v / now

/-- The values of series `e` within a factor `seriesReach` of `now`. -/
def seriesNear (e : ESeries) (now : Rat) : List (String × Rat) :=
  (ESeries.resistors e).items.filter fun p => ratioFrom now p.2 ≤ seriesReach

/-- A pair of parts of series `e` (R1, R2), each with the series' tolerance, for which the
output stays in the window `lo`–`hi`; the pair nearest to the resistors `n₁`, `n₂` now. -/
def seriesPair (e : ESeries) (Vs n₁ n₂ lo hi : Rat) : Option ((String × Rat) × (String × Rat)) :=
  let t : Rat := e.tolerancePct / 100
  let ok := fun (r₁ r₂ : Rat) =>
    lo ≤ Divider.outQ Vs (r₁ * (1 + t)) (r₂ * (1 - t)) &&
      Divider.outQ Vs (r₁ * (1 - t)) (r₂ * (1 + t)) ≤ hi
  let cost := fun (r₁ r₂ : Rat) => ratioFrom n₁ r₁ * ratioFrom n₂ r₂
  let near₂ := seriesNear e n₂
  (seriesNear e n₁).foldl (fun best p => near₂.foldl (fun best q =>
    if !ok p.2 q.2 then best else match best with
      | some (p', q') => if cost p.2 q.2 < cost p'.2 q'.2 then some (p, q) else some (p', q')
      | none => some (p, q)) best) none

/-- The series with a tolerance at least as tight as `e`'s, from `e` on. -/
def seriesFrom (e : ESeries) : List ESeries :=
  [ESeries.e6, .e12, .e24, .e48, .e96].filter (·.tolerancePct ≤ e.tolerancePct)

/-- The fix of a failed divider with parts of series `e`, in words: the nearest pair of parts
of `e`, or else of the first series with a tighter tolerance that has one. -/
def dividerSeriesFix (e : ESeries) (Vs a₁ b₁ a₂ b₂ lo hi : Rat) : String :=
  let pair := fun (f : ESeries) =>
    (seriesPair f Vs ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) lo hi).map fun (p, q) =>
      s!"R1 = {p.1} and R2 = {q.1} ({f.name}, ±{f.tolerancePct}%)"
  match pair e with
  | some t => s!". Fix with {e.name} parts: {t}"
  | none => match (seriesFrom e).drop 1 |>.findSome? pair with
    | some t => s!". No pair of {e.name} parts fits (±{e.tolerancePct}% is too loose). \
        Fix with tighter parts: {t}"
    | none => s!". No pair of standard parts fits, even at ±1%: widen the window"

/-- Validate a raw `divider` certificate. -/
def verifyDivider (c : DividerLit) : Except String VerifiedDivider := do
  unless c.kind = "divider" do throw s!"kind: expected \"divider\", got \"{c.kind}\""
  checkVector "data" #[c.supply, c.r1Low, c.r1High, c.r2Low, c.r2High, c.low, c.high] 7
  let Vs := c.supply.toRat
  let a₁ := c.r1Low.toRat
  let b₁ := c.r1High.toRat
  let a₂ := c.r2Low.toRat
  let b₂ := c.r2High.toRat
  let lo := c.low.toRat
  let hi := c.high.toRat
  if h : (0 ≤ Vs ∧ 0 < a₁ ∧ 0 < a₂ ∧ lo ≤ Divider.outQ Vs b₁ a₂ ∧ Divider.outQ Vs a₁ b₂ ≤ hi) ∧
      a₁ ≤ b₁ ∧ a₂ ≤ b₂ then
    pure ⟨Vs, a₁, b₁, a₂, b₂, lo, hi, h.1, h.2⟩
  else
    unless decide (0 ≤ Vs ∧ 0 < a₁ ∧ 0 < a₂) do
      throw "supply must not be negative, resistances must be positive"
    unless decide (a₁ ≤ b₁ ∧ a₂ ≤ b₂) do
      throw "r1Low, r2Low: must be at most r1High, r2High"
    let fix := match ← dividerSeries c with
      | some e => dividerSeriesFix e Vs a₁ b₁ a₂ b₂ lo hi
      | none => ""
    throw s!"the output ranges from {showDec (Divider.outQ Vs b₁ a₂) 3} V to {
      showDecUp (Divider.outQ Vs a₁ b₂) 3} V; the window is {showDec lo 3} V to {showDec hi 3} V\
      {fix}"

/-- `verifyDivider` of a certificate's JSON value. -/
def verifyDividerOfJson (j : Json) : Except String VerifiedDivider := do
  let c ← fromJson? (α := DividerLit) j
  verifyDivider c

/-- Parse a JSON string and `verifyDivider` it. -/
def verifyDividerJson (s : String) : Except String VerifiedDivider := do
  let j ← Json.parse s
  verifyDividerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsDivider

open Englib.Run Englib.Cert

/-- Checks `divider` certificates. -/
def checkDivider : KindCheck := .simple fun contents => do
  let V ← verifyDividerJson contents
  let note ← match Json.parse contents >>= fromJson? with
    | .ok (c : DividerLit) => dividerSeriesNote c
    | .error e => throw e
  pure ("within-window",
    s!"  ({V.Vs} V supply; {note}",
    ["tolerances from the resistor datasheets"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "divider", check := checkDivider }]

end Englib.Cert.Kinds.ElectronicsDivider

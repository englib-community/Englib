/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Levelling
public import Englib.Core.Elementary.Sqrt
public import Mathlib.Data.Rat.BigOperators

/-!
# Levelling loop certificates (JSON)

A `levelling-loop` certificate claims that a loop of levelling closes within its tolerance
(`Englib.Geomatic.Levelling`): the height steps measured around a closed loop sum to the
misclosure, which must be at most `c √L`, with `L` the length of the loop and `c` the coefficient
of the specification that applies:

```json
{ "kind": "levelling-loop", "steps": [{...}, ...], "lengths": [{...}, ...],
  "coefficient": {...} }
```

Units: m for the steps, km for the lengths, m per √km for the coefficient (a specification of
`12 mm √L` is `0.012`). The coefficient comes from the specification of the survey, which the
certificate carries; Englib does not transcribe it.

## Main definitions

* `Cert.LevellingLit`, `Cert.VerifiedLevelling`, `Cert.verifyLevellingJson`.

## Main statements

* `Cert.VerifiedLevelling.misclosure_le`: **the misclosure is at most `c √L`**.
* `Cert.VerifiedLevelling.adjusted_closes`: the steps corrected in proportion to the lengths
  close exactly.

## Tags

certificate, JSON, levelling, misclosure, survey
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LevellingLit where
  /-- Must be `"levelling-loop"`. -/
  kind : String
  /-- Height steps measured around the loop (m). -/
  steps : Array RatLit
  /-- Lengths of the legs (km). -/
  lengths : Array RatLit
  /-- Coefficient `c` of the tolerance `c √L` (m per √km). -/
  coefficient : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: lengths not negative, a positive total, a coefficient not negative, and the
misclosure squared at most `c² L`. -/
def LevellingCheck {n : ℕ} (d l : Fin n → ℚ) (c : ℚ) : Prop :=
  (∀ i, 0 ≤ l i) ∧ 0 < ∑ i, l i ∧ 0 ≤ c ∧ Levelling.misclosure d ^ 2 ≤ c ^ 2 * ∑ i, l i

instance {n : ℕ} (d l : Fin n → ℚ) (c : ℚ) : Decidable (LevellingCheck d l c) := by
  unfold LevellingCheck; infer_instance

/-- A verified `levelling-loop` certificate. -/
structure VerifiedLevelling where
  /-- Number of legs. -/
  n : ℕ
  /-- Steps (m). -/
  d : Fin n → ℚ
  /-- Lengths (km). -/
  l : Fin n → ℚ
  /-- Coefficient (m per √km). -/
  c : ℚ
  /-- **Proof** of the check. -/
  ok : LevellingCheck d l c

/-- **The misclosure is at most `c √L`.** -/
theorem VerifiedLevelling.misclosure_le (V : VerifiedLevelling) :
    |((Levelling.misclosure V.d : ℚ) : ℝ)| ≤ V.c * Real.sqrt (∑ i, (V.l i : ℝ)) := by
  obtain ⟨-, hL, hc, h⟩ := V.ok
  have hc' : (0 : ℝ) ≤ V.c := by exact_mod_cast hc
  have hsum : ((∑ i, V.l i : ℚ) : ℝ) = ∑ i, (V.l i : ℝ) := Rat.cast_sum _ _
  have h' : ((Levelling.misclosure V.d : ℚ) : ℝ) ^ 2 ≤ (V.c : ℝ) ^ 2 * ∑ i, (V.l i : ℝ) := by
    rw [← hsum]; exact_mod_cast h
  have hL' : (0 : ℝ) ≤ ∑ i, (V.l i : ℝ) := by rw [← hsum]; exact_mod_cast hL.le
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hc', ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h'

/-- **The steps corrected in proportion to the lengths close exactly.** -/
theorem VerifiedLevelling.adjusted_closes (V : VerifiedLevelling) :
    Levelling.misclosure (Levelling.adjusted V.d V.l) = 0 :=
  Levelling.adjusted_closes V.d V.l V.ok.2.1.ne'

/-- Validate a raw `levelling-loop` certificate. -/
def verifyLevelling (c : LevellingLit) : Except String VerifiedLevelling := do
  unless c.kind = "levelling-loop" do
    throw s!"kind: expected \"levelling-loop\", got \"{c.kind}\""
  let n := c.steps.size
  if n = 0 then throw "steps: no step given"
  checkVector "steps" c.steps n
  checkVector "lengths" c.lengths n
  checkVector "coefficient" #[c.coefficient] 1
  let d : Fin n → ℚ := fun i => vecEntry c.steps i
  let l : Fin n → ℚ := fun i => vecEntry c.lengths i
  let k := c.coefficient.toRat
  if h : LevellingCheck d l k then pure ⟨n, d, l, k, h⟩
  else
    unless decide (∀ i, 0 ≤ l i) do throw "lengths: a length is negative"
    let L := ∑ i, l i
    unless decide (0 < L) do throw "lengths: the loop has no length"
    unless decide (0 ≤ k) do throw "coefficient: must not be negative"
    let m := Levelling.misclosure d
    throw s!"misclosure: the loop misses closing by {showShort (|m| * 1000)} mm, more than the \
      tolerance of {showShort (k * 1000)} mm × √{showShort L} km (about \
      {showShort (k * 1000 * SqrtBounds.hi L)} mm). The loop must be measured again"

/-- Parse a JSON string and `verifyLevelling` it. -/
def verifyLevellingJson (s : String) : Except String VerifiedLevelling := do
  let j ← Json.parse s
  let c ← fromJson? (α := LevellingLit) j
  verifyLevelling c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticLevelling

open Englib.Run Englib.Cert

/-- Checks `levelling-loop` certificates. -/
def checkLevelling : KindCheck := .simple fun contents => do
  let V ← verifyLevellingJson contents
  pure ("loop-closes",
    s!"  (misclosure {showShort (Levelling.misclosure V.d * 1000)} mm over " ++
      s!"{showShort (∑ i, V.l i)} km; ",
    ["the coefficient of the tolerance from the specification of the survey",
      "random errors growing with the square root of the length"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "levelling-loop", check := checkLevelling }]

end Englib.Cert.Kinds.GeomaticLevelling

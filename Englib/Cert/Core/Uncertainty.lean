/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Uncertainty

/-!
# Tolerance certificates (JSON)

A `tolerance` certificate claims that a weighted sum of parts stays within limits.

```json
{ "kind": "tolerance", "parts": [{"weight": {}, "nominal": {}, "tolerance": {}}],
  "low": {}, "high": {} }
```

## Main definitions

* `Cert.ToleranceLit`, `Cert.VerifiedTolerance`, `Cert.verifyToleranceJson`.

## Main statements

* `Cert.VerifiedTolerance.mem`: what is proved.

## Implementation notes

Worst case, for every value of the parts within their tolerances.

## Tags

certificate, JSON, tolerance
-/

@[expose] public section

open Englib.Run Finset

namespace Englib.Cert

/-- A part (raw). -/
structure PartLit where
  /-- Weight in the sum. -/
  weight : RatLit
  /-- Nominal value. -/
  nominal : RatLit
  /-- Tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ToleranceLit where
  /-- Must be `"tolerance"`. -/
  kind : String
  /-- Parts. -/
  parts : Array PartLit
  /-- Lowest allowed sum. -/
  low : RatLit
  /-- Highest allowed sum. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified tolerance certificate. -/
structure VerifiedTolerance where
  /-- Number of parts. -/
  n : ℕ
  /-- The parts. -/
  stack : Uncertainty.Stack n
  /-- **Proof** of the check. -/
  ok : stack.Check

/-- **The sum is within its limits.** -/
theorem VerifiedTolerance.mem (V : VerifiedTolerance) {x : Fin V.n → ℝ}
    (hx : ∀ i, |x i - V.stack.nominal i| ≤ V.stack.tolerance i) :
    (V.stack.low : ℝ) ≤ ∑ i, (V.stack.weight i : ℝ) * x i ∧
      ∑ i, (V.stack.weight i : ℝ) * x i ≤ V.stack.high := Uncertainty.Stack.mem V.ok hx

/-- What would make a tolerance stack pass, computed exactly: the part whose tolerance to
tighten (the one that adds the most), the share to which every tolerance would have to shrink,
and the shift of the nominal sum that would centre it between the limits. -/
def toleranceFixes (w nom tol : List ℚ) (low high : ℚ) : String :=
  let mid := (List.zipWith (· * ·) w nom).sum
  let worst := (List.zipWith (fun a t => |a| * t) w tol).sum
  let centre := (low + high) / 2
  let allowed := min (high - mid) (mid - low)
  if allowed < 0 then
    s!" The nominal sum {showShort mid} is already outside the limits: change the nominal \
      values first, for example move the sum by {showShort (centre - mid)} to the middle of the \
      limits"
  else
    let need := worst - allowed
    let parts := (List.zipWith (fun a t => |a| * t) w tol).zipIdx
    let (big, i) := parts.foldl (fun b p => if b.1 < p.1 then p else b) (0, 0)
    let wi := |w.getD i 1|
    let ti := tol.getD i 0
    let one := if need < big && 0 < wi then
        [s!"tighten part {i + 1} from ±{showShort ti} to ±{showShort (ti - need / wi)}"]
      else []
    let pct := ((allowed / worst * 1000).floor : ℚ) / 10
    let all := if 0 < worst then [s!"tighten every tolerance to {showShort pct}% of what it is \
      now"] else []
    let shift := if 2 * worst ≤ high - low && mid ≠ centre then
        [s!"move the nominal sum by {showShort (centre - mid)} to the middle of the limits \
          (then today's tolerances fit)"]
      else []
    let fixes := one ++ all ++ shift
    if fixes.isEmpty then "" else s!" Fix: {", or ".intercalate fixes}"

/-- Validate a raw `tolerance` certificate. -/
def verifyTolerance (c : ToleranceLit) : Except String VerifiedTolerance := do
  unless c.kind = "tolerance" do throw s!"kind: expected \"tolerance\", got \"{c.kind}\""
  checkVector "limits" #[c.low, c.high] 2
  if c.parts.isEmpty then throw "parts: none given"
  for x in c.parts, i in [0:c.parts.size] do
    checkVector s!"parts[{i}]" #[x.weight, x.nominal, x.tolerance] 3
  let t : Uncertainty.Stack c.parts.size := ⟨fun i => c.parts[i].weight.toRat,
    fun i => c.parts[i].nominal.toRat, fun i => c.parts[i].tolerance.toRat, c.low.toRat,
    c.high.toRat⟩
  if h : t.Check then pure ⟨_, t, h⟩
  else
    unless decide (∀ i, 0 ≤ t.tolerance i) do throw "parts: a tolerance is negative"
    let w := c.parts.toList.map (·.weight.toRat)
    let nom := c.parts.toList.map (·.nominal.toRat)
    let tol := c.parts.toList.map (·.tolerance.toRat)
    throw (s!"the sum can be anywhere from {showShort (t.middle - t.worst)} to " ++
      s!"{showShort (t.middle + t.worst)}, beyond the limits {showShort t.low} and " ++
      s!"{showShort t.high}.{toleranceFixes w nom tol t.low t.high}")

/-- Parse a JSON string and `verifyTolerance` it. -/
def verifyToleranceJson (s : String) : Except String VerifiedTolerance := do
  let j ← Json.parse s
  let c ← fromJson? (α := ToleranceLit) j
  verifyTolerance c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreUncertainty

open Englib.Run Englib.Cert

/-- Checks `tolerance` certificates. -/
def checkTolerance : KindCheck := .custom fun kind contents report => do
  match verifyToleranceJson contents with
  | .ok V =>
    let evidence := ["every part is within its tolerance"]
    report true [("kind", kind), ("verdict", "sum-within-limits"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (sum within [{V.stack.low}, {V.stack.high}], {V.n} parts; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tolerance", check := checkTolerance }]

end Englib.Cert.Kinds.CoreUncertainty

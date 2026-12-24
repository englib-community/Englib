/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.CentralDifference.Defs
public import Englib.Core.Modes.Defs

/-!
# Natural frequencies from computed modes: definitions

The definitions of `Englib.Core.Modes.Residual` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ModeResidual

open CentralDiff (Entry)

/-- One entry of the stiffness added to the product `K v`: `x vⱼ` at row `i`, and `x vᵢ` at
row `j` too if `j ≠ i`. -/
def addKv (v : Array Rat) (y : Array Rat) (e : Entry) : Array Rat :=
  let z := y.modify e.1 (· + e.2.2 * v.getD e.2.1 0)
  if e.1 = e.2.1 then z else z.modify e.2.1 (· + e.2.2 * v.getD e.1 0)

/-- The product `K v`, in one pass over the entries of the stiffness. -/
def kmul (n : Nat) (E : List Entry) (v : Array Rat) : Array Rat :=
  E.foldl (addKv v) (Array.replicate n 0)

/-- The two sums of the residual test: `Σ rᵢ² / mᵢ` and `Σ mᵢ vᵢ²`, with
`r = K v − μ M v` (`M` the diagonal of the lumped masses `m`). -/
def residSums (m : Array Rat) (E : List Entry) (v : Array Rat) (μ : Rat) : Rat × Rat :=
  let y := kmul m.size E v
  (List.range m.size).foldl (fun acc i =>
    let mi := m.getD i 0
    let vi := v.getD i 0
    let ri := y.getD i 0 - μ * mi * vi
    (acc.1 + ri * ri / mi, acc.2 + mi * vi * vi)) (0, 0)

/-- The test that some natural frequency lies in `[lo, hi]` hertz, for a computed mode shape `v`
and value `μ`: with `a = (2 π⁺ lo)²` and `b = (2 π⁻ hi)²` (`π⁻ < π < π⁺`, `Modes.piLo`,
`Modes.piHi`), `0 ≤ lo ≤ hi`, `a ≤ μ ≤ b` and the residual is at most `μ − a` and at most `b − μ`:
`Σ rᵢ² / mᵢ ≤ (μ − a)² Σ mᵢ vᵢ²`, the same with `b − μ`, and `Σ mᵢ vᵢ² > 0`. -/
def nearOk (m : Array Rat) (E : List Entry) (v : Array Rat) (μ lo hi : Rat) : Bool :=
  let s := residSums m E v μ
  let a := (2 * Modes.piHi * lo) * (2 * Modes.piHi * lo)
  let b := (2 * Modes.piLo * hi) * (2 * Modes.piLo * hi)
  decide (0 < s.2) && decide (0 ≤ lo) && decide (lo ≤ hi) && decide (a ≤ μ) && decide (μ ≤ b) &&
    decide (s.1 ≤ (μ - a) * (μ - a) * s.2) && decide (s.1 ≤ (b - μ) * (b - μ) * s.2)

/-- The model's check: every index in range and every mass positive. -/
def modelOk (m : Array Rat) (E : List Entry) : Bool :=
  E.all (fun e => decide (e.1 < m.size) && decide (e.2.1 < m.size)) &&
    (List.range m.size).all fun i => decide (0 < m.getD i 0)

end ModeResidual

end Englib

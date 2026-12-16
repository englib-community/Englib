/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Sliding-mode control: robust tracking despite a bounded model error: definitions

The definitions of `Englib.Control.SlidingMode` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace SlidingMode

/-- The numbers of a sliding-mode design, as exact rationals: the bound `F` on the model error,
the margin `η`, the switching gain `k`, the boundary layer `φ`, the surface slope `λ` (`lam`),
bounds `s0` and `e0` on the initial `|s|` and `|e|`, and the claimed reaching time and peak
error. -/
structure Design where
  /-- Bound on the model error `|d|`. -/
  F : Rat
  /-- Reaching margin `η`. -/
  eta : Rat
  /-- Switching gain `k`. -/
  k : Rat
  /-- Boundary layer `φ` (`0`: ideal switching). -/
  phi : Rat
  /-- Surface slope `λ` in `s = ė + λ e`. -/
  lam : Rat
  /-- Bound on the initial `|s(0)|`. -/
  s0 : Rat
  /-- Bound on the initial `|e(0)|`. -/
  e0 : Rat
  /-- Claimed time by which `|s| ≤ φ`. -/
  reach : Rat
  /-- Claimed bound on `|e(t)|` for all `t ≥ 0`. -/
  peak : Rat

namespace Design

/-- A valid design: `F ≥ 0`, `η > 0`, `φ ≥ 0`, `λ > 0`, `k ≥ F + η`, `s0, e0 ≥ 0`,
`reach ≥ max(0, (s0 − φ)/η)` and `peak ≥ max(e0, max(s0, φ)/λ)`. -/
def Valid (D : Design) : Prop :=
  0 ≤ D.F ∧ 0 < D.eta ∧ 0 ≤ D.phi ∧ 0 < D.lam ∧ D.F + D.eta ≤ D.k ∧ 0 ≤ D.s0 ∧ 0 ≤ D.e0 ∧
    0 ≤ D.reach ∧ D.s0 - D.phi ≤ D.eta * D.reach ∧ D.e0 ≤ D.peak ∧
    max D.s0 D.phi ≤ D.lam * D.peak

instance (D : Design) : Decidable D.Valid := by unfold Valid; infer_instance

end Design

end SlidingMode

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: EN 1993-1-1:2005, axial compression

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## EN 1993-1-1:2005, axial compression -/

/-- Curve `b` at `λ = 1`: `χ = 0.5970`, so at least `0.5969`. -/
example : (0.5969 : ℝ) ≤ EN1993.chi .b 1 :=
  EN1993.le_chi (m := 1) .b (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num [EN1993.phi, EN1993.Curve.alpha, EN1993.plateau])
    (by norm_num [EN1993.phi, EN1993.Curve.alpha, EN1993.plateau])

/-- HEB 200, S355, weak axis, curve `c`, `L_cr = 4 m` (N, mm). The partial
factors `1` are test values, not a national choice. -/
def heb200 (N : ℚ) (p₁ p₂ p₃ : Prop) : EN1993.Compression where
  NEd := N
  area := 7808
  fy := 355
  young := 210000
  inertia := 20030000
  length := 4000
  curve := .c
  national := ⟨.france, ⟨"Englib tests", "invented", "1", "1", .none, .standard⟩, 1, 1⟩
  ClassAtMost3 := p₁
  CurveFromTable62 := p₂
  TorsionNotGoverning := p₃

/-- 1400 kN complies once the evidence is given (slenderness at most `1.034`). -/
example (p₁ p₂ p₃ : Prop) (h₁ : p₁) (h₂ : p₂) (h₃ : p₃) :
    EN1993.compressionRule.Complies (heb200 1400000 p₁ p₂ p₃) :=
  EN1993.Compression.complies _ (piSq := 98696 / 10000) (m := 1034 / 1000)
    (by norm_num [EN1993.Compression.Check, EN1993.Compression.ratio, heb200, EN1993.phi,
      EN1993.Curve.alpha, EN1993.plateau, piSqCertified]) h₁ h₂ h₃

/-- 1500 kN fails the same check. -/
example (p₁ p₂ p₃ : Prop) :
    ¬ (heb200 1500000 p₁ p₂ p₃).Check (98696 / 10000) (1034 / 1000) := by
  norm_num [EN1993.Compression.Check, EN1993.Compression.ratio, heb200, EN1993.phi,
    EN1993.Curve.alpha, EN1993.plateau, piSqCertified]

end Englib.Tests

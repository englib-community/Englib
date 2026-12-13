/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Reference data

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Reference data -/

/-- Between the rod experiments: accepted. Enrichment 5 % or too much boron: refused. -/
example :
    let use (e b : ℚ) : Nuclear.Application := ⟨Nuclear.rodCode,
      [("enrichment", e), ("fissionEnergy", 3 / 10), ("pitch", 13 / 10), ("waterToFuel", 18 / 10),
        ("hydrogenToFissile", 120), ("boron", b)], ⟨9 / 10, 2 / 100, 5 / 100, True, 0⟩⟩
    (use 4 1000).Check (Nuclear.rodValidation (5 / 1000) 2) ∧
      ¬ (use 5 1000).Check (Nuclear.rodValidation (5 / 1000) 2) ∧
      ¬ (use 4 3000).Check (Nuclear.rodValidation (5 / 1000) 2) := by
  decide +kernel

/-- The building of the tests is in range; one ten times larger is refused. -/
example :
    Validity.InHull Nuclear.cvtrRange [("volume", Nuclear.cvtrVolume), ("steam", 7600)] ∧
    ¬ Validity.InHull Nuclear.cvtrRange
      [("volume", 10 * Nuclear.cvtrVolume), ("steam", 7600)] := by
  decide +kernel

/-- 1200 °C: within the American limit, not below the French one. -/
example : ∀ R ∈ Nuclear.coolingRegulations,
    (⟨1200, 1 / 10, 1 / 200, True, True⟩ : Nuclear.CoolingResult).Check R ↔
      R.country = .unitedStates := by
  decide +kernel

end Englib.Tests

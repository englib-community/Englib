/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Lattices, steam generator, containment, pressure equipment

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Lattices, steam generator, containment, pressure equipment -/

/-- A use between the two lattices is accepted; power reactor enrichment is refused. -/
example : (⟨Nuclear.latticeCode, Nuclear.latticePoint (82 / 100),
      ⟨9 / 10, 5 / 1000, 5 / 100, True, 0⟩⟩ : Nuclear.Application).Check
        (Nuclear.latticeValidation 2) ∧
    ¬ (⟨Nuclear.latticeCode, [("enrichment", 4), ("pelletDiameter", 52578 / 100000),
      ("pitch", 82 / 100), ("temperature", 25), ("boron", 0)],
      ⟨9 / 10, 5 / 1000, 5 / 100, True, 0⟩⟩ : Nuclear.Application).Check
        (Nuclear.latticeValidation 2) := by
  decide +kernel

/-- Invented steam generator: accepted in the tested range, refused outside it. -/
example : (⟨10, 30, 320, 280⟩ : Nuclear.SteamGenerator).Check
      [[("speed", 1)], [("speed", 5)]] [("speed", 3)] 300 ∧
    ¬ (⟨10, 30, 320, 280⟩ : Nuclear.SteamGenerator).Check
      [[("speed", 1)], [("speed", 5)]] [("speed", 6)] 300 := by
  decide +kernel

/-- Invented containment: accepted in the tested range, refused outside it. -/
example : (⟨1000, 100, 300, 1 / 2⟩ : Nuclear.Containment).Check
      [[("T", 300)], [("T", 450)]] [("T", 400)] 1000 400 400 ∧
    ¬ (⟨1000, 100, 300, 1 / 2⟩ : Nuclear.Containment).Check
      [[("T", 300)], [("T", 450)]] [("T", 500)] 1000 400 400 := by
  decide +kernel

/-- Invented steels: 50 J is enough at 590 MPa and not at 600 MPa. -/
example : ∀ R ∈ Nuclear.materialRegulations,
    R.Holds ⟨22 / 100, 50, 590⟩ ∧ ¬ R.Holds ⟨22 / 100, 50, 600⟩ := by
  decide +kernel

/-- Invented circuit: a test at 1.2 times the design pressure passes, 1.19 does not. -/
example : ∀ R ∈ Nuclear.circuitRegulations,
    R.Check ⟨100, 100, 100, 105, 115, 120, 10, ⟨2, 2, 2, 2, 2⟩, True⟩ ∧
    ¬ R.Check ⟨100, 100, 100, 105, 115, 119, 10, ⟨2, 2, 2, 2, 2⟩, True⟩ := by
  decide +kernel

end Englib.Tests

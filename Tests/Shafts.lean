/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Shafts under bending, torsion and axial force

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## The test, and what it proves -/

/-- A solid shaft of 40 mm under 400 N·m of bending and 600 N·m of torque: about 104 MPa of von
Mises stress, within 150 MPa. -/
theorem shaft40_ok : ShaftStress.Check ShaftStress.piLo 150 40 0 0 400000 600000 := by
  decide +kernel

/-- So the von Mises stress is within 150 MPa at every point of the section. -/
example {r θ : ℝ} (h0 : 0 ≤ r) (h : r ≤ (40 : ℚ) / 2) :
    (ShaftStress.ofRat 40 0 0 400000 600000).misesSqAt r θ ≤ ((150 : ℚ) : ℝ) ^ 2 :=
  ShaftStress.mises_le shaft40_ok ShaftStress.piLo_le h0 h

/-- At 30 mm the same loads give about 247 MPa: the test fails. -/
theorem shaft30_not_ok : ¬ ShaftStress.Check ShaftStress.piLo 150 30 0 0 400000 600000 := by
  decide +kernel

/-! ## Certificates -/

/-- A fraction in JSON. -/
def shq (n d : Int) : String := s!"\{\"num\": {n}, \"den\": {d}}"

/-- A shaft-strength certificate with one solid section of diameter `d` mm. -/
def shaftCert (d : Int) : String :=
  s!"\{\"kind\": \"shaft-strength\", \"allowed\": {shq 150 1}, \"sections\": [" ++
  s!"\{\"name\": \"seat\", \"outer\": {shq d 1}, \"bending\": {shq 400000 1}, " ++
  s!"\"torque\": {shq 600000 1}}]}"

#guard (Cert.verifyShaftStrengthJson (shaftCert 40)).toBool

#guard Cert.verifyShaftStrengthJson (shaftCert 30) matches
  .error "sections[0] (seat): the von Mises stress reaches about 165% of the allowed 150 at \
    the surface. An outer diameter of 35.445 (inner diameter and loads unchanged) would pass"

end Englib.Tests

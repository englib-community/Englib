/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Environmental biotechnology (wetland, biosorption, sterile insects, biofilter)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Wetland: 30 e^(−1) ≈ 11.04. -/
#guard decide (Cert.WetlandOutflowCheck 30 (1 / 10) 5000 500 12)
#guard !decide (Cert.WetlandOutflowCheck 30 (1 / 10) 5000 500 11)

/- Langmuir: 10 × 1 × 1 / (1 + 1) = 5, at most the capacity. -/
#guard Langmuir.uptake (10 : ℚ) 1 1 = 5
#guard decide (Cert.LangmuirUptakeCheck 10 1 1 5)
#guard !decide (Cert.LangmuirUptakeCheck 10 1 1 6)

/- Sterile: 1 / (1 + 9) = 1/10. -/
#guard SterileInsect.fertile (1 : ℚ) 9 = 1 / 10
#guard decide (Cert.SterileReleaseCheck 1 9 (1 / 10))
#guard !decide (Cert.SterileReleaseCheck 1 8 (1 / 10))

/- Biofilter: 100 / 2 = 50 s; 2 × 1 / 100 = 1/50. -/
#guard Biofilter.loading (2 : ℚ) 1 100 = 1 / Biofilter.residence 100 2
#guard decide (Cert.BiofilterLoadCheck 100 2 1 50 (1 / 50))
#guard !decide (Cert.BiofilterLoadCheck 100 2 1 51 (1 / 50))

end Englib.Tests

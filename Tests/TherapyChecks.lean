/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Biomedical (dose accumulation, implant share, bone strain, bioprint shear)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Dosing: 10 / (1 − 1/4) = 40 / 3; the third peak 10 + 2.5 + 0.625. -/
#guard Dosing.peak (10 : ℚ) (1 / 4) 2 = 105 / 8
#guard decide (Cert.DoseAccumulationCheck 10 (1 / 4) (40 / 3))
#guard !decide (Cert.DoseAccumulationCheck 10 (1 / 4) 13)

/- Implant: bone share 68 / 178. -/
#guard decide (Cert.ImplantShareCheck 110 1 17 4 (68 / 178))
#guard !decide (Cert.ImplantShareCheck 110 1 17 4 (69 / 178))

/- Bone: 10 / 17000 inside 0.0002 … 0.0015. -/
#guard decide (Cert.BoneStrainCheck 10 17000 (2 / 10000) (15 / 10000))
#guard !decide (Cert.BoneStrainCheck 30 17000 (2 / 10000) (15 / 10000))

/- Shear: 4 / π ≈ 1.2732 with μ = Q = r = 1. -/
#guard decide (Cert.BioprintShearCheck 1 1 1 (12733 / 10000))
#guard !decide (Cert.BioprintShearCheck 1 1 1 (12732 / 10000))

end Englib.Tests

/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Cert.Core.Optimization.Cone

/-!
# Tests: cone programs

The largest eigenvalue of `[[2, 1], [1, 2]]` is 3: minimise `−⟨A, X⟩` over positive semidefinite
`X` of trace 1.
-/

namespace Englib.Tests.ConeProgram

open Englib.Cert Englib.ConeProgram

meta def eigen : Program :=
  { cones := [.psd 2], c := #[-2, -1, -1, -2], rows := [([(0, 1), (3, 1)], 1)] }

meta def lower (y bound : Rat) : Bool :=
  let s := slackFrom eigen.c eigen.rows [y]
  eigen.lowerOk [y] (factoriseAll (fun j => s.getD j 0) eigen.cones 0) bound

#guard lower (-3) (-3)
#guard lower (-4) (-4)
-- Below the largest eigenvalue there is no dual point.
#guard !lower (-29 / 10) (-29 / 10)
-- A dual point does not show more than its value.
#guard !lower (-3) (-2)

end Englib.Tests.ConeProgram

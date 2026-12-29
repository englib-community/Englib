/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.MoldPart
public import Englib.Manufacturing.Mold

/-!
# Moulded part certificates: what a verified one means

## Main statements

* `Cert.VerifiedMoldPart.safe`: the mesh is closed and oriented, and every face is in order.
-/

@[expose] public section

open Englib.Manufacturing.Mold

namespace Englib.Cert

/-- **A verified `mold-part` certificate**: the mesh is a closed oriented surface of positive
volume; the pull direction is not zero; every triangle is in the upper half of the part, with an
outward normal making an acute (or right) angle with the pull direction, or in the lower half with
an obtuse (or right) angle; and the square of the sine of the angle between its plane and the
pull direction is at least the square of the stated bound. The mesh may cross itself: that is not
checked. -/
theorem VerifiedMoldPart.safe (V : VerifiedMoldPart) :
    V.mesh.Closed ∧ 0 < V.mesh.six ∧ 0 < V.M.pull.dot V.M.pull ∧
    ∀ t ∈ V.mesh.tris, V.M.Right V.mesh t ∧
      ((V.M.sn : ℝ) / V.M.sd) ^ 2 ≤
        (((V.mesh.normal t).dot V.M.pull : Int) : ℝ) ^ 2 /
          ((((V.mesh.normal t).dot (V.mesh.normal t) : Int) : ℝ) *
            ((V.M.pull.dot V.M.pull : Int) : ℝ)) := by
  obtain ⟨hc, hv, hd, hsd, ht⟩ := checkMould_sound V.ok
  exact ⟨hc, hv, hd, fun t htm => ⟨ht t htm, (ht t htm).sin_sq hd hsd⟩⟩

end Englib.Cert

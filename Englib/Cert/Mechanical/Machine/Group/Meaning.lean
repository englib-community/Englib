/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Machine.Group
public import Englib.Mechanical.Machine.Group

/-!
# Joint group certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedJointGroup.balanced`.
-/

@[expose] public section

open Englib.Cert Finset

namespace Englib.Cert

/-- **The stresses balance the load and are allowed.** -/
theorem VerifiedJointGroup.balanced (V : VerifiedJointGroup) :
    ∑ i, V.data.area i * V.data.sx i = V.data.fx ∧
      ∑ i, V.data.area i * V.data.sy i = V.data.fy ∧
      ∑ i, V.data.area i * (V.data.x i * V.data.sy i - V.data.y i * V.data.sx i) = V.data.m ∧
      ∀ i, V.data.sx i ^ 2 + V.data.sy i ^ 2 ≤ V.allowed ^ 2 :=
  Group.Joint.ok ((Group.Joint.checkQ_iff _ _).mp V.ok)

end Englib.Cert

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Range
public import Englib.Core.Validity

/-!
# What an accepted range of validity means

`Range.inHullB_sound`: if the checker found the point of use in the hull of the tests, then it
is in the range of `Englib.Core.Validity`: it has a parameter, each parameter lies between two
tests, and it gives every parameter that a test records. The statement is about the numbers of
the certificate; whether the tests were made, and made well, is evidence that stays outside.
-/

@[expose] public section

namespace Englib.Cert.Range

open Englib Validity

/-- **An accepted range is the range of validity of `Core.Validity`.** -/
theorem inHullB_sound {tests : List Point} {a : Point} (h : inHullB tests a = true) :
    InHull tests a :=
  of_decide_eq_true h

/-- Outside every test (above the highest one), the range check refuses. -/
theorem inHullB_false_of_gt {tests : List Point} {a : Point} {x : String × Rat} (hx : x ∈ a)
    (h : ∀ t ∈ tests, ∀ y ∈ t, y.1 = x.1 → y.2 < x.2) : inHullB tests a = false := by
  unfold inHullB
  exact decide_eq_false (not_inHull_of_gt hx h)

end Englib.Cert.Range

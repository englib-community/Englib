/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dimensional.Defs
public import Englib.Core.Validation.FewTests.Defs

/-!
# A few tests in dimensionless groups: definitions

The definitions of `Englib.Core.Validation.FewTests.Groups` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace FewTests

open Dimensional

/-- The least value (`top = false`) or the greatest (`top = true`) of group `i` when each quantity
is in its interval of the box `X`: every quantity at the end that makes the group smaller, or
larger, according to the sign of its exponent. -/
def groupEnd (S : PiSet) (X : Box) (top : Bool) (i : Fin S.k) : Rat :=
  S.powVal i 1 fun q =>
    let r := X.getD q.val (0, 0)
    if decide (0 ≤ S.G i q) = top then r.2 else r.1

/-- The box of the groups, for quantities in the box `X`. -/
def groupBox (S : PiSet) (X : Box) : Box :=
  ((List.finRange S.k).map fun i => (groupEnd S X false i, groupEnd S X true i)).toArray

/-- The box `C` holds the groups of every point of the box `X` of quantities: the quantities are
positive, the exponents of the groups are integers, and the two ends of each group lie in `C`. -/
def groupsIn (S : PiSet) (X C : Box) : Bool :=
  (List.finRange S.n).all (fun q => decide (0 < (X.getD q.val (0, 0)).1)) &&
    (List.finRange S.k).all fun i =>
      let c := C.getD i.val (0, 0)
      S.intPowB i 1 && decide (c.1 ≤ groupEnd S X false i) && decide (groupEnd S X true i ≤ c.2)

/-- A claim whose inputs are dimensionless groups of physical quantities. -/
structure Grouped where
  /-- The groups, with the data that proves them a complete set. -/
  S : PiSet
  /-- The domain of use, in the quantities. -/
  dom : Box
  /-- The box of each test, in the quantities. -/
  tests : Array Box
  /-- The quantities of each test as set. -/
  points : Array (Array Rat)

/-- The quantities `x` are in the box `X`, and their groups are exactly `g`. -/
def pointOk (S : PiSet) (X : Box) (x g : Array Rat) : Bool :=
  (List.finRange S.n).all (fun q =>
    let r := X.getD q.val (0, 0)
    decide (r.1 ≤ x.getD q.val 0) && decide (x.getD q.val 0 ≤ r.2)) &&
    (List.finRange S.k).all fun i =>
      decide (g.getD i.val 0 = S.powVal i 1 fun q => x.getD q.val 0)

/-- The groups are a complete set, one per input of `P`; the domain and the tests of `P` hold the
groups of the domain and of the tests given in the quantities. -/
def Grouped.check (G : Grouped) (P : Problem) : Bool :=
  G.S.okB && decide (P.n = G.S.k) && groupsIn G.S G.dom P.dom &&
    decide (P.tests.size ≤ G.tests.size) &&
      (List.range P.tests.size).all fun i =>
        match P.tests[i]?, G.tests[i]? with
        | some t, some X =>
          groupsIn G.S X t.range && pointOk G.S X (G.points.getD i #[]) t.at_
        | _, _ => false

end FewTests

end Englib

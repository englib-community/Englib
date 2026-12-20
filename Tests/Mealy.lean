/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Mealy machines

Checks of `Englib.Core.Mealy`: a toggle and a copy of it with an extra state.
-/

namespace Englib.Tests.Mealy

open Englib.Mealy

/-- A toggle: input 0 flips the state and outputs the new one (0 or 1). -/
def toggle : Machine := ⟨#[#[some (1, 1)], #[some (0, 0)]]⟩

/-- The same toggle with state 0 split into 0 and 2. -/
def toggle3 : Machine := ⟨#[#[some (1, 1)], #[some (2, 0)], #[some (1, 1)]]⟩

/-- A toggle that outputs 1 twice before switching back. -/
def wrong : Machine := ⟨#[#[some (1, 1)], #[some (2, 1)], #[some (0, 0)]]⟩

/-- The relation `{(0,0), (1,1), (0,2)}`, its places found by a search. -/
def rel : Relation where
  pairs := #[(0, 0), (1, 1), (0, 2)]
  idx q := if q == (0, 0) then 0 else if q == (1, 1) then 1 else 2

#guard toggle.run 0 [0, 0, 0] == some [1, 0, 1]
#guard toggle3.run 0 [0, 0, 0] == some [1, 0, 1]
#guard rel.check toggle toggle3 .equivalent 1 0 0
-- a relation without the pair `(0, 2)` is not closed
#guard !({ rel with pairs := #[(0, 0), (1, 1)] } : Relation).check toggle toggle3 .equivalent 1 0 0
-- no relation passes for machines that differ
#guard !({ pairs := #[(0, 0), (1, 1), (0, 2)], idx := rel.idx } : Relation).check toggle wrong
  .equivalent 1 0 0
-- an input the left machine does not allow: fine for `conforms`, not for `equivalent`
#guard ({ pairs := #[(0, 0)], idx := fun _ => 0 } : Relation).check ⟨#[#[none]]⟩ toggle
  .conforms 1 0 0 == true
#guard !({ pairs := #[(0, 0)], idx := fun _ => 0 } : Relation).check ⟨#[#[none]]⟩ toggle
  .equivalent 1 0 0

end Englib.Tests.Mealy

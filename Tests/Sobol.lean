/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Core.Probability.Sobol.Defs

/-!
# Tests: Sobol' indices

`x + y z` with uniform inputs on `[0, 1]` has variance `1/12 + 7/144`.
-/

namespace Englib.Tests.Sobol

open Englib.Sobol

meta def unit : Nat → Input := fun _ => ⟨0, 1⟩

meta def model : Model := [(1, [1, 0, 0]), (1, [0, 1, 1])]

#guard mean 3 unit model == 3 / 4
#guard variance 3 unit model == 19 / 144
#guard firstIndex 3 unit model 0 == 12 / 19
#guard firstIndex 3 unit model 1 == 3 / 19
-- The interaction of `y` and `z` counts in the total index only.
#guard totalIndex 3 unit model 1 == 4 / 19

end Englib.Tests.Sobol

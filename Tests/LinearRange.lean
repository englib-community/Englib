/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Optimization.LinearRange.Defs

/-!
# Tests: ranges forced by linear limits

Terms that cancel, and bounds proved or refused by multipliers.
-/

open Englib.LinearRange

#guard cancels []
#guard cancels [(1, 2), (0, 5), (1, -2), (0, -5)]
#guard !cancels [(1, 2), (0, 5), (1, -2), (0, -4)]
#guard !cancels [(3, 1), (1, -1)]

/-- Two lengths and their sum. -/
def measures : Array Row :=
  #[{ terms := [(0, 1)], low := some 995, high := some 1005 },
    { terms := [(1, 1)], low := some 1995, high := some 2005 },
    { terms := [(0, 1), (1, 1)], low := some 2990, high := none }]

#guard atLeast measures [(0, 1), (1, 1)] [(0, 1), (1, 1)] 2990
#guard !atLeast measures [(0, 1), (1, 1)] [(0, 1), (1, 1)] 2991
#guard !atLeast measures [(0, 1)] [(0, 1), (1, 1)] 2990
-- the first length is at least the sum minus the second: 2990 - 2005
#guard atLeast measures [(0, 1)] [(2, 1), (1, -1)] 985
-- the sum has no upper limit to use
#guard !atLeast measures (negate [(0, 1), (1, 1)]) [(2, -1)] 0
#guard !atLeast measures [(0, 1)] [(7, 1)] 0

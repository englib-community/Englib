/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: sums and checks on several cores

`Englib.Core.Parallel`: the parallel sum and check give the plain results, also for an empty
list, a list shorter than one chunk, and a failure in the last chunk.
-/

open Englib

-- An exact sum over several chunks (1000 pieces, chunks of 256): the same fraction.
#guard Par.sum (fun k : ℕ => (1 : ℚ) / (k + 1)) (List.range 1000) =
  ((List.range 1000).map fun k : ℕ => (1 : ℚ) / (k + 1)).sum

-- Empty and short lists.
#guard Par.sum (fun k : ℕ => (k : ℚ)) [] = 0
#guard Par.sum (fun k : ℕ => (k : ℚ)) [1, 2, 3] = 6
#guard Par.all (fun _ : ℕ => false) []

-- A failure in the last chunk is found; a check that holds everywhere passes.
#guard !Par.all (fun k : ℕ => k != 999) (List.range 1000)
#guard Par.all (fun k : ℕ => k < 1000) (List.range 1000)

-- Chunks put back together give the list.
#guard (Par.chunks 3 (List.range 10)).flatten = List.range 10
#guard (Par.chunks 3 (List.range 10)).length = 4

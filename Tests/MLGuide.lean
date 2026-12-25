/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.NeuralNet.Farkas

/-!
# The Lean examples of the machine-learning guide

The code that `docs/machine-learning.md` shows; `scripts/check_ml_guide.py` compares them.
-/

open Englib NeuralNet

namespace Englib.Tests.MLGuide

-- [guide: network]
/-- y = max(0, x₁ + x₂) + max(0, x₁ − x₂). -/
def toy : List Layer :=
  [⟨[[1, 1], [1, -1]], [0, 0]⟩,   -- z₁ = x₁ + x₂ and z₂ = x₁ − x₂, then ReLU
   ⟨[[1, 1]], [0]⟩]               -- y = a₁ + a₂

#guard eval toy [1, 1 / 2] = [2]                    -- run the network at one input
#guard bounds toy [-1, -1] [1, 1] = ([0], [4])      -- interval propagation over the box
-- [end]

-- [guide: intervals]
/-- Every input of the box gives an output between 0 and 4. -/
theorem toy_le_four {x : List ℚ} (hx : InBox [-1, -1] [1, 1] x) :
    InBox [0] [4] (eval toy x) :=
  InBox.mono (by decide +kernel) (eval_mem_bounds toy hx)
-- [end]

-- [guide: tree]
/-- The claim: y ≤ 2 on the box [−1, 1]². -/
def claim : Farkas.Query := { net := toy, lo := [-1, -1], hi := [1, 1], c := [1], d := 2 }

/-- The proof: split on the sign of z₁, then on that of z₂. -/
def tree : Farkas.PTree :=
  .split (1, 0) 0
    (.leaf [(0, 1, 0, -1)])                 -- z₁ ≤ 0: y = a₂ ≤ 2
    (.split (1, 1) 0
      (.leaf [(0, 1, 0, -1)])               -- z₂ ≤ 0: y = a₁ ≤ 2
      (.leaf [(0, 1, 0, -1), (3, 0, 0, -1), (3, 0, 1, -1),
        (0, 0, 0, -1), (0, 0, 1, -1)]))     -- both active: y = 2 x₁ ≤ 2

#guard Farkas.check (Farkas.prep claim) tree        -- the checker accepts the proof
#guard !Farkas.check (Farkas.prep { claim with d := 19 / 10 }) tree   -- y ≤ 1.9 is false
-- [end]

-- [guide: theorem]
/-- The proof tree passes, recomputed by Lean's kernel. -/
theorem tree_ok : Farkas.check (Farkas.prep claim) tree = true := by
  rw [Farkas.check, Par.all_eq]   -- the parallel loop is the plain one (a proved lemma)
  cbv                             -- compute both sides, with a proof

/-- **Every input of the box gives an output of at most 2.** -/
theorem toy_le_two {x : List ℚ} (hx : InBox [-1, -1] [1, 1] x) :
    dot [1] (eval toy x) ≤ 2 :=
  Farkas.sound tree_ok hx
-- [end]

/-- info: 'Englib.Tests.MLGuide.toy_le_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toy_le_two

end Englib.Tests.MLGuide

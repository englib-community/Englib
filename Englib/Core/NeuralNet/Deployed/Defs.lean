/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Farkas.Defs
public import Englib.Core.NeuralNet.FloatGap.Defs

/-!
# Claims on a network as deployed: definitions

The definitions of `Englib.Core.NeuralNet.Deployed` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Deployed

open Farkas (AnyClaim)

/-- Each claim `(c, d)` of the first list, on the outputs as deployed, is covered by the claim
`(c, d')` at the same place of the second, on the exact outputs: `d' + Σ |c_k| G_k ≤ d`, with `G`
the gaps between the two. -/
def claimsOk (G : List Rat) : List (List Rat × Rat) → List (List Rat × Rat) → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.1 == q.1 && decide (q.2 + absDot p.1 G ≤ p.2) && claimsOk G ps qs
  | _, _ => false

/-- The same for claims of which at least one must hold: the same weights and strictness, and
`d' + Σ |c_k| G_k ≤ d`. -/
def anyOk (G : List Rat) : List AnyClaim → List AnyClaim → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.a == q.a && p.c == q.c && p.strict == q.strict &&
      decide (q.d + absDot p.c G ≤ p.d) && anyOk G ps qs
  | _, _ => false

end Deployed

end NeuralNet

end Englib

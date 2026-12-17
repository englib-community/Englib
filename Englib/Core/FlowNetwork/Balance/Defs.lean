/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Graph

/-!
# Flow diagrams: balance at every node, and a relief path for every vessel: definitions

The definitions of `Englib.Core.FlowNetwork.Balance` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace FlowBalance

/-- A directed path along the lines of `g`, each followed from its `u` to its `v` (the drawn
direction): `Downstream g s v` says that `v` can be reached from `s` going with the arrows. -/
inductive Downstream {n : Nat} (g : FinGraph n) (s : Fin n) : Fin n → Prop
  /-- Every node is downstream of itself. -/
  | refl : Downstream g s s
  /-- Follow one more line, in its drawn direction. -/
  | tail {e : Edge n} : Downstream g s e.u → e ∈ g.edges → Downstream g s e.v

/-- One step of the search: mark every node at the end of a line that starts at a marked node. -/
def dexpand {n : Nat} (g : FinGraph n) (m : Fin n → Bool) : Fin n → Bool := fun v =>
  m v || g.edges.any fun e => m e.u && decide (e.v = v)

/-- `k` steps of the search from `s`. -/
def downAux {n : Nat} (g : FinGraph n) (s : Fin n) : Nat → Fin n → Bool
  | 0 => fun v => decide (v = s)
  | k + 1 => dexpand g (downAux g s k)

/-- The nodes downstream of `s` (`n` steps are enough for `n` nodes). -/
def down {n : Nat} (g : FinGraph n) (s : Fin n) : Fin n → Bool := downAux g s n

namespace Net

variable {N}

end Net

end FlowBalance

end Englib

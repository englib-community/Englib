/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Reliability.FaultTree.Defs

/-!
# Single points of failure: definitions

The definitions of `Englib.Core.Reliability.SinglePoint` that the checker runs (see there for
what they mean), without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.FaultTree

mutual
/-- Whether the tree's event happens when exactly the basic events `i` with `s i` happen. -/
def occurs (s : Nat → Bool) : FaultTree → Bool
  | basic i => s i
  | and a b => occurs s a && occurs s b
  | or a b => occurs s a || occurs s b
  | vote k ts => occursV s k ts

/-- Whether at least `k` of the inputs happen (built one input at a time, as `voteEv`). -/
def occursV (s : Nat → Bool) : Nat → Inputs → Bool
  | 0, _ => true
  | _ + 1, .nil => false
  | k + 1, .cons t r => if occurs s t then occursV s k r else occursV s (k + 1) r
end

/-- Whether basic event `i` alone (all others not happening) causes the tree's event. -/
def alone (i : Nat) (t : FaultTree) : Bool := occurs (· == i) t

/-- The basic events of `t` (each once) that cause it alone. -/
def singlePoints (t : FaultTree) : List Nat := (t.leaves.eraseDups).filter (alone · t)

end Englib.FaultTree

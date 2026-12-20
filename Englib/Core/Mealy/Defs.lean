/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Mealy machines: definitions

The definitions of `Englib.Core.Mealy` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Mealy

/-- A deterministic **Mealy machine** with states and inputs numbered from 0: in state `s`, on
input `i`, `step s i` is `some (t, o)` (it moves to state `t` and emits output `o`) or `none`
(the input is not allowed there). -/
structure Machine where
  /-- The transition table: `delta[s][i]`. -/
  delta : Array (Array (Option (Nat × Nat)))

namespace Machine

variable (M : Machine)

/-- The transition of state `s` on input `i`. -/
def step (s i : Nat) : Option (Nat × Nat) := (M.delta.getD s #[]).getD i none

/-- **The outputs** emitted from state `s` on a sequence of inputs, or `none` if some input of
the sequence is not allowed when it comes. -/
def run : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | s, i :: is =>
    match M.step s i with
    | none => none
    | some (t, o) => (run t is).map (o :: ·)

end Machine

/-- What is claimed of two machines `L` (left) and `R` (right): `equivalent`, the same outputs
for every input sequence and the same inputs allowed, or `conforms`, the same outputs for every
input sequence that `L` allows (`R` may allow more). -/
inductive Claim where
  /-- The same outputs and the same allowed inputs. -/
  | equivalent
  /-- The same outputs wherever the left machine allows the inputs. -/
  | conforms
  deriving DecidableEq, Repr

/-- A relation between the states of two machines, given as a list of pairs, with `idx`
mapping a pair to its place in the list (any function: the check verifies what it gives). -/
structure Relation where
  /-- The pairs of states (left, right). -/
  pairs : Array (Nat × Nat)
  /-- Where a pair is in `pairs` (checked, so a wrong answer only makes the check fail). -/
  idx : Nat × Nat → Nat

namespace Relation

variable (rel : Relation)

/-- The pair `q` is in the relation, at the place `idx q`. -/
def has (q : Nat × Nat) : Bool := rel.pairs[rel.idx q]? == some q

/-- On input `i`, the pair `(a, b)` steps to a pair of the relation with the same output (or,
for `conforms`, the left machine does not allow `i`). -/
def stepOk (L R : Machine) (claim : Claim) (a b i : Nat) : Bool :=
  match L.step a i, R.step b i with
  | none, none => true
  | none, some _ => claim == .conforms
  | some _, none => false
  | some (a', o₁), some (b', o₂) => o₁ == o₂ && rel.has (a', b')

/-- **The check**: the pair of initial states is in the relation, and every pair of it steps,
on every one of the `nI` inputs, to a pair of it with the same output. A relation that passes
is a bisimulation (`equivalent`) or a simulation on the left machine's inputs (`conforms`).
Linear in the number of pairs times the number of inputs. -/
def check (L R : Machine) (claim : Claim) (nI s₀ t₀ : Nat) : Bool :=
  rel.has (s₀, t₀) &&
    rel.pairs.all fun q => (List.range nI).all fun i => rel.stepOk L R claim q.1 q.2 i

end Relation

end Mealy

end Englib

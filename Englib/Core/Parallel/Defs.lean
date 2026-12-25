/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Sums and checks run on several cores, proved equal to the plain ones: definitions

The definitions of `Englib.Core.Parallel` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section
universe u v

namespace Englib

namespace Par

/-- How many pieces each task handles: enough that starting a task costs little next to the
work, few enough that a large certificate gives every core something to do. Any value gives the
same results; it only changes the speed. -/
def chunkSize : Nat := 256

/-- `l` cut into pieces of length `c` (the last one shorter); `[]` for an empty list, `[l]`
when `c = 0`. -/
def chunks {α : Type u} (c : Nat) : List α → List (List α)
  | [] => []
  | a :: l => if c = 0 then [a :: l] else
      (a :: l).take c :: chunks c ((a :: l).drop c)
termination_by l => l.length
decreasing_by
  rename_i h
  simp only [List.length_drop, List.length_cons]
  omega

/-- Whether `p` holds on all of `l`, one task per chunk of `chunkSize` pieces. -/
def all {α : Type u} (p : α → Bool) (l : List α) : Bool :=
  let tasks := ((chunks chunkSize l).map fun ch => Task.spawn fun _ => ch.all p).toArray
  tasks.toList.all Task.get

/-- `f` applied to each entry of `l`, one task per chunk of `c` entries (`c` small when each entry
is long to compute). -/
def map {α : Type u} {β : Type v} (c : Nat) (f : α → β) (l : List α) : List β :=
  let tasks := ((chunks c l).map fun ch => Task.spawn fun _ => ch.map f).toArray
  tasks.toList.flatMap Task.get

/-- The sum of `f` over `l`, one task per chunk of `chunkSize` pieces, added in order. -/
def sum {α : Type u} {β : Type v} [Add β] [Zero β] (f : α → β) (l : List α) : β :=
  let tasks := ((chunks chunkSize l).map fun ch => Task.spawn fun _ => (ch.map f).sum).toArray
  (tasks.toList.map Task.get).sum

end Par

end Englib


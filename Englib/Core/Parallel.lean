/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sums and checks run on several cores, proved equal to the plain ones

Large certificates (a mesh of many triangles, a long list of cases) check one independent piece
after another. `Par.sum` and `Par.all` cut the work into chunks of `Par.chunkSize` pieces and
run each chunk as a Lean `Task`, so that a compiled checker uses every core. Logically a task
is only a delayed value (`Task.get (Task.spawn f) = f ()` holds by definition), and
`Par.sum_eq` and `Par.all_eq` say that the results are those of the plain sum and check: a
claim proved about the plain one holds for the parallel one, with nothing more to trust.

The order of the sum is kept (chunk by chunk), so an exact sum gives the same fraction.

## Main definitions

* `Par.chunks`: a list cut into pieces of a given length.
* `Par.sum`, `Par.all`: the sum of `f` over a list, and whether `p` holds on all of it, one
  task per chunk.

## Main statements

* `Par.flatten_chunks`: the chunks, put back together, give the list.
* `Par.sum_eq`, `Par.sum_range`: **`Par.sum` is the plain sum**.
* `Par.all_eq`: **`Par.all` is the plain check**.

## Tags

parallel, task, performance, checker

## Summary

- Contents: sums and checks over a list, one task per chunk
- Results: **equal to the plain sum and check, by proof**
-/

@[expose] public section

namespace Englib

namespace Par

/-- How many pieces each task handles: enough that starting a task costs little next to the
work, few enough that a large certificate gives every core something to do. Any value gives the
same results; it only changes the speed. -/
def chunkSize : ℕ := 256

/-- `l` cut into pieces of length `c` (the last one shorter); `[]` for an empty list, `[l]`
when `c = 0`. -/
def chunks {α : Type*} (c : ℕ) : List α → List (List α)
  | [] => []
  | a :: l => if c = 0 then [a :: l] else
      (a :: l).take c :: chunks c ((a :: l).drop c)
termination_by l => l.length
decreasing_by
  rename_i h
  simp only [List.length_drop, List.length_cons]
  omega

theorem flatten_chunks {α : Type*} (c : ℕ) : ∀ l : List α, (chunks c l).flatten = l
  | [] => by simp [chunks]
  | a :: l => by
    rw [chunks]
    split
    · simp
    · rw [List.flatten_cons, flatten_chunks c ((a :: l).drop c), List.take_append_drop]
termination_by l => l.length
decreasing_by
  rename_i h
  simp only [List.length_drop, List.length_cons]
  omega

/-- The sum of `f` over `l`, one task per chunk of `chunkSize` pieces, added in order. -/
def sum {α β : Type*} [AddMonoid β] (f : α → β) (l : List α) : β :=
  let tasks := ((chunks chunkSize l).map fun ch => Task.spawn fun _ => (ch.map f).sum).toArray
  (tasks.toList.map Task.get).sum

/-- **`Par.sum` is the plain sum.** -/
theorem sum_eq {α β : Type*} [AddMonoid β] (f : α → β) (l : List α) :
    sum f l = (l.map f).sum := by
  simp only [sum, List.map_map]
  have : (Task.get ∘ fun ch : List α => Task.spawn fun _ => (ch.map f).sum) =
      fun ch => (ch.map f).sum := rfl
  rw [this]
  conv_rhs => rw [← flatten_chunks chunkSize l]
  rw [List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- **`Par.sum` over `0, …, n − 1` is the sum over `Finset.range n`.** -/
theorem sum_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    sum f (List.range n) = ∑ k ∈ Finset.range n, f k := by
  rw [sum_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- Whether `p` holds on all of `l`, one task per chunk of `chunkSize` pieces. -/
def all {α : Type*} (p : α → Bool) (l : List α) : Bool :=
  let tasks := ((chunks chunkSize l).map fun ch => Task.spawn fun _ => ch.all p).toArray
  tasks.toList.all Task.get

/-- **`Par.all` is the plain check.** -/
theorem all_eq {α : Type*} (p : α → Bool) (l : List α) : all p l = l.all p := by
  simp only [all, List.all_map]
  have : (Task.get ∘ fun ch : List α => Task.spawn fun _ => ch.all p) = fun ch => ch.all p :=
    rfl
  rw [this]
  conv_rhs => rw [← flatten_chunks chunkSize l]
  rw [List.all_flatten]

end Par

end Englib

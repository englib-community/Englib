/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Parallel.Defs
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
* `Par.near_eq`, `Par.near3_eq`, `Par.near4_eq`, `Par.near6_eq`: a table with a private copy of a
  few entries, which keeps the cores from waiting for each other, is the table itself.

## Tags

parallel, task, performance, checker

## Summary

- Contents: sums and checks over a list, one task per chunk
- Results: **equal to the plain sum and check, by proof**
-/

@[expose] public section

namespace Englib

namespace Par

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

/-- **`Par.map` is `List.map`**, whatever the size of the chunks. -/
theorem map_eq {α β : Type*} (c : ℕ) (f : α → β) (l : List α) : map c f l = l.map f := by
  simp only [map, List.flatMap_map]
  have : (fun ch : List α => (Task.spawn fun _ => ch.map f).get) = fun ch => ch.map f := rfl
  rw [this, List.flatMap_def, ← List.map_flatten, flatten_chunks]

/-- **`Par.all` is the plain check.** -/
theorem all_eq {α : Type*} (p : α → Bool) (l : List α) : all p l = l.all p := by
  simp only [all, List.all_map]
  have : (Task.get ∘ fun ch : List α => Task.spawn fun _ => ch.all p) = fun ch => ch.all p :=
    rfl
  rw [this]
  conv_rhs => rw [← flatten_chunks chunkSize l]
  rw [List.all_flatten]

/-- **`near` is the table itself.** -/
theorem near_eq {α : Type*} (k : ℕ) (f : ℕ → α) : (near k f).get = f := by
  funext i; unfold near Near.get; dsimp only; split_ifs with h
  · rw [h]
  · rfl

/-- **`near3` is the table itself.** -/
theorem near3_eq {α : Type*} (k : ℕ) (f : ℕ → Fin 3 → α) : (near3 k f).get = f := by
  funext i j; unfold near3 Near3.get; dsimp only; split_ifs with h h0 h1
  · rw [h, h0]
  · rw [h, h1]
  · rw [h, show j = 2 by omega]
  · rfl

/-- **`near4` is the table itself.** -/
theorem near4_eq {α : Type*} (k : ℕ) (f : ℕ → ℕ → α) : (near4 k f).get = f := by
  funext i j; unfold near4 Near4.get; dsimp only; split_ifs <;> simp_all

/-- **`near6` is the table itself.** -/
theorem near6_eq {α : Type*} (k : ℕ) (f : ℕ → ℕ → α) : (near6 k f).get = f := by
  funext i j; unfold near6 Near6.get; dsimp only; split_ifs <;> simp_all

/-- **A table read is the function.** -/
theorem tab_eq {α : Type*} (n : ℕ) (f : ℕ → α) : (tab n f).get = f := by
  funext i
  simp only [Tab.get, tab, map_eq]
  split_ifs with h
  · simp
  · rfl

end Par

end Englib

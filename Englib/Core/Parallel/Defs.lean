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
def chunkSize : Nat := 64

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

/-! ### Data close to a task

Every task that reads an object shared with other tasks updates its reference counter, and the
cores then wait for each other. A table read hundreds of times per piece can make many cores as slow
as one. The functions below are a table with a private copy of the few entries a piece needs. They
are equal to the table itself (`near_eq`, `near3_eq`, `near4_eq`). To use one, name the copy first
(`let L := Par.near k f`) and then give `L.get` for the table: the copy is then made once. -/

/-- A table and a copy of its entry `k`. -/
structure Near (α : Type u) where
  /-- Which entry is copied. -/
  k : Nat
  /-- The copy. -/
  v : α
  /-- The table. -/
  f : Nat → α

/-- Entry `i`, from the copy if possible. -/
@[noinline] def Near.get {α : Type u} (L : Near α) (i : Nat) : α := if i = L.k then L.v else L.f i

/-- The table `f`, with entry `k` at hand. -/
@[noinline] def near {α : Type u} (k : Nat) (f : Nat → α) : Near α :=
  ⟨k, f k, f⟩

/-- A table with three entries per piece, and a copy of those of piece `k`. -/
structure Near3 (α : Type u) where
  /-- Which piece is copied. -/
  k : Nat
  /-- Entry 0. -/
  v0 : α
  /-- Entry 1. -/
  v1 : α
  /-- Entry 2. -/
  v2 : α
  /-- The table. -/
  f : Nat → Fin 3 → α

/-- Entry `j` of piece `i`, from the copy if possible. -/
@[noinline] def Near3.get {α : Type u} (L : Near3 α) (i : Nat) (j : Fin 3) : α :=
  if i = L.k then (if j = 0 then L.v0 else if j = 1 then L.v1 else L.v2) else L.f i j

/-- The table `f`, with the entries of piece `k` at hand. -/
@[noinline] def near3 {α : Type u} (k : Nat) (f : Nat → Fin 3 → α) : Near3 α :=
  ⟨k, f k 0, f k 1, f k 2, f⟩

/-- A table with several entries per piece, and a copy of the first four of piece `k`. -/
structure Near4 (α : Type u) where
  /-- Which piece is copied. -/
  k : Nat
  /-- Entry 0. -/
  v0 : α
  /-- Entry 1. -/
  v1 : α
  /-- Entry 2. -/
  v2 : α
  /-- Entry 3. -/
  v3 : α
  /-- The table. -/
  f : Nat → Nat → α

/-- Entry `j` of piece `i`, from the copy if possible. -/
@[noinline] def Near4.get {α : Type u} (L : Near4 α) (i j : Nat) : α :=
  if i = L.k then
    if j = 0 then L.v0 else if j = 1 then L.v1 else if j = 2 then L.v2
    else if j = 3 then L.v3 else L.f i j
  else L.f i j

/-- The table `f`, with the first four entries of piece `k` at hand. -/
@[noinline] def near4 {α : Type u} (k : Nat) (f : Nat → Nat → α) : Near4 α :=
  ⟨k, f k 0, f k 1, f k 2, f k 3, f⟩

/-- A table with several entries per piece, and a copy of the first six of piece `k`. -/
structure Near6 (α : Type u) where
  /-- Which piece is copied. -/
  k : Nat
  /-- Entry 0. -/
  v0 : α
  /-- Entry 1. -/
  v1 : α
  /-- Entry 2. -/
  v2 : α
  /-- Entry 3. -/
  v3 : α
  /-- Entry 4. -/
  v4 : α
  /-- Entry 5. -/
  v5 : α
  /-- The table. -/
  f : Nat → Nat → α

/-- Entry `j` of piece `i`, from the copy if possible. -/
@[noinline] def Near6.get {α : Type u} (L : Near6 α) (i j : Nat) : α :=
  if i = L.k then
    if j = 0 then L.v0 else if j = 1 then L.v1 else if j = 2 then L.v2
    else if j = 3 then L.v3 else if j = 4 then L.v4 else if j = 5 then L.v5 else L.f i j
  else L.f i j

/-- The table `f`, with the first six entries of piece `k` at hand. -/
@[noinline] def near6 {α : Type u} (k : Nat) (f : Nat → Nat → α) : Near6 α :=
  ⟨k, f k 0, f k 1, f k 2, f k 3, f k 4, f k 5, f⟩

/-- The values of a function at `0, …, n − 1`, computed once. -/
structure Tab (α : Type u) where
  /-- The values. -/
  a : Array α
  /-- The function. -/
  f : Nat → α

/-- The function again, read from the table where it can be. -/
@[noinline] def Tab.get {α : Type u} (L : Tab α) (i : Nat) : α :=
  if h : i < L.a.size then L.a[i] else L.f i

/-- The table of `f` at `0, …, n − 1`, filled on several cores. -/
@[noinline] def tab {α : Type u} (n : Nat) (f : Nat → α) : Tab α :=
  { a := (map chunkSize f (List.range n)).toArray, f := f }

end Par

end Englib


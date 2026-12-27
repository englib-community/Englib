/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Rainflow counting: definitions

The definitions of `Englib.Materials.Rainflow` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib. They are stated for any type with an order and a
difference: the checker runs them on integers, the theorems speak of the real numbers.

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section
universe u

namespace Englib

namespace Rainflow

variable {α : Type u} [LE α] [DecidableLE α] [DecidableEq α] [Sub α]

/-- The distance between two values. -/
def gap (x y : α) : α := if x ≤ y then y - x else x - y

/-- Add a value to the turning points found so far (the last one first): a value equal to the last
one is left out, and a value that goes on in the same direction replaces it. -/
def addPoint (x : α) : List α → List α
  | [] => [x]
  | [a] => if x = a then [a] else [x, a]
  | a :: b :: t =>
    if x = a then a :: b :: t
    else if (b ≤ a ∧ a ≤ x) ∨ (x ≤ a ∧ a ≤ b) then x :: b :: t
    else x :: a :: b :: t

/-- **The turning points** of a history: its first and last values and every value where it changes
direction, in order. -/
def turning (l : List α) : List α := (l.foldl (fun s x => addPoint x s) []).reverse

/-- One value more for the four-point count: `d` comes after the points `c, b, a, …` still open
(the last one first). While the step from `b` to `c` is not larger than the step before it and the
step after it, `b` and `c` form a closed cycle and are taken out. -/
def feed (d : α) : List α → List (α × α) → List α × List (α × α)
  | c :: b :: a :: t, out =>
    if gap b c ≤ gap a b ∧ gap b c ≤ gap c d then feed d (a :: t) ((b, c) :: out)
    else (d :: c :: b :: a :: t, out)
  | s, out => (d :: s, out)

/-- **The four-point count** of a list of turning points: the points left open (the residue, the
last one first) and the closed cycles. -/
def count (l : List α) : List α × List (α × α) := l.foldl (fun r d => feed d r.1 r.2) ([], [])

/-- The greatest value of a list, or `a` if that is greater. -/
def top (a : α) (l : List α) : α := l.foldl (fun m x => if m ≤ x then x else m) a

/-- A history that repeats, arranged to start at its greatest value and to end there. -/
def closed : List α → List α
  | [] => []
  | a :: t =>
    let l := a :: t
    let m := top a t
    l.dropWhile (fun x => decide (x ≠ m)) ++ l.takeWhile (fun x => decide (x ≠ m)) ++ [m]

/-- **The cycles of a history**: the full cycles, and the half cycles (the steps between neighbours
in the residue). For a history that repeats, `closed` comes first. -/
def cycles (repeating : Bool) (l : List α) : List (α × α) × List (α × α) :=
  let r := count (turning (if repeating then closed l else l))
  (r.2, r.1.zip r.1.tail)

end Rainflow

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.Clash.Defs

/-!
# Building models: references that hold together, and a load path to the ground: definitions

The definitions of `Englib.Building.ModelReferences` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330204`
-/

@[expose] public section

namespace Englib

namespace ModelRefs

/-- A building model: `n` elements. -/
structure Model where
  /-- Number of elements. -/
  n : Nat
  /-- The element is a storey (a level of the building). -/
  isStorey : Nat → Bool
  /-- The element can host others (for example a wall or a slab). -/
  canHost : Nat → Bool
  /-- The storey the element is on, if given. -/
  storey : Nat → Option Nat
  /-- The element that hosts it (for a door or a window: the wall), if any. -/
  host : Nat → Option Nat
  /-- The element is structural (load-bearing). -/
  struct : Nat → Bool
  /-- The element is a foundation. -/
  found : Nat → Bool
  /-- The elements that support it. -/
  sup : Nat → List Nat
  /-- Its bounding box (lowest and highest corners), if given. -/
  box : Nat → Option (Clash.Box Rat)

namespace Model

variable (M : Model)

/-- The check of the references of element `k`. -/
def refOk (k : Nat) : Bool :=
  (match M.storey k with
    | some s => decide (s < M.n) && M.isStorey s
    | none => true) &&
  (match M.host k with
    | some h => decide (h < M.n) && M.canHost h && M.storey h == M.storey k
    | none => true) &&
  (M.sup k).all fun j => decide (j < M.n) && M.struct j

/-- Every element's references hold together. -/
def refsOk : Bool := (List.range M.n).all M.refOk

/-- Foundations are structural, and every other structural element is supported by a
structural element numbered before it. -/
def loadPathOk : Bool :=
  (List.range M.n).all fun k =>
    (!M.found k || M.struct k) &&
      (!M.struct k || M.found k || (M.sup k).any fun j => decide (j < k) && M.struct j)

/-- The box of element `k`, if given, has its lowest corner below its highest one. -/
def boxOk (k : Nat) : Bool :=
  match M.box k with
  | some b => decide (∀ i, b.lo i ≤ b.hi i)
  | none => true

/-- A load path from element `k` down to a foundation. -/
inductive Grounded : Nat → Prop
  /-- A foundation is grounded. -/
  | found {k : Nat} : M.found k = true → Grounded k
  /-- An element supported by a grounded element is grounded. -/
  | step {k j : Nat} : j ∈ M.sup k → Grounded j → Grounded k

variable {M}

end Model

end ModelRefs

end Englib

namespace Englib

namespace ModelRefs

namespace Model

variable (M : Model)

/-- Elements `a` and `b` touch (their boxes share a point), when both boxes are given.
Over `Rat`, the model's `touch` (`touchQ_eq`). -/
def touchQ (a b : Nat) : Bool :=
  match M.box a, M.box b with
  | some x, some y => decide (Clash.OverlapQ x y)
  | _, _ => true

/-- The position check: every box is well formed; every element touches its host and each of
its supports, when their boxes are given. Over `Rat`, the model's `placeOk` (`placeOkQ_eq`). -/
def placeOkQ : Bool :=
  (List.range M.n).all fun k =>
    M.boxOk k && (match M.host k with
      | some h => M.touchQ k h
      | none => true) && (M.sup k).all (M.touchQ k)

variable {M}

end Model

end ModelRefs

end Englib

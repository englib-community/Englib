/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Equations.Krawczyk.Defs
public import Englib.Electrical.Power.ACGrid.Defs

/-!
# AC power flow: a true solution exists, and only one, near the solver's: definitions

The definitions of `Englib.Electrical.Power.PowerFlow` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace PowerFlow

/-- The kind of a bus. -/
inductive BusKind where
  /-- The voltage is given (the reference bus). -/
  | slack
  /-- The active and reactive powers are given. -/
  | pq
  /-- The active power and the voltage magnitude are given. -/
  | pv
  deriving DecidableEq, Repr

/-- The sum of a list of formulas. -/
def sumF : List Formula → Formula
  | [] => .const 0
  | a :: l => .add a (sumF l)

variable {n : Nat}

/-- The real part of the voltage of bus `i`: unknown `i`. -/
def reF (i : Fin n) : Formula := .var i

/-- The imaginary part of the voltage of bus `i`: unknown `n + i`. -/
def imF (i : Fin n) : Formula := .var (n + i)

variable (g : ACGrid n Rat)

/-- The difference of real parts along line `j`, as a formula. -/
def dReF (j : Fin g.graph.numEdges) : Formula :=
  .sub (reF (g.graph.edge j).u) (reF (g.graph.edge j).v)

/-- The difference of imaginary parts along line `j`, as a formula. -/
def dImF (j : Fin g.graph.numEdges) : Formula :=
  .sub (imF (g.graph.edge j).u) (imF (g.graph.edge j).v)

/-- The net current leaving bus `i` through the lines, as a formula. -/
def netF (q : Fin g.graph.numEdges → Formula) (i : Fin n) : Formula :=
  sumF ((List.finRange g.graph.numEdges).map fun j =>
    .sub (if (g.graph.edge j).u = i then q j else .const 0)
      (if (g.graph.edge j).v = i then q j else .const 0))

/-- The first given value of bus `i`: input `2n + 2i`. -/
def spec₁ (i : Fin n) : Nat := 2 * n + 2 * i

/-- The second given value of bus `i`: input `2n + 2i + 1`. -/
def spec₂ (i : Fin n) : Nat := 2 * n + 2 * i + 1

variable {g}

end PowerFlow

end Englib

namespace Englib

namespace PowerFlow

variable {n : Nat}

variable (g : ACGrid n Rat)

/-- The real part of the current of line `j`, as a formula:
`(r / z²) (re_u − re_v) + (x / z²) (im_u − im_v)`.
Over `Rat`, the model's `curReF` (`curReFQ_eq`). -/
def curReFQ (j : Fin g.graph.numEdges) : Formula :=
  .add (.mul (.const (g.res j / g.impSqQ j)) (dReF g j))
    (.mul (.const (g.rea j / g.impSqQ j)) (dImF g j))

/-- The imaginary part of the current of line `j`, as a formula:
`(r / z²) (im_u − im_v) − (x / z²) (re_u − re_v)`.
Over `Rat`, the model's `curImF` (`curImFQ_eq`). -/
def curImFQ (j : Fin g.graph.numEdges) : Formula :=
  .sub (.mul (.const (g.res j / g.impSqQ j)) (dImF g j))
    (.mul (.const (g.rea j / g.impSqQ j)) (dReF g j))

/-- The active power bus `i` sends into the grid, as a formula.
Over `Rat`, the model's `activeF` (`activeFQ_eq`). -/
def activeFQ (i : Fin n) : Formula :=
  .add (.mul (reF i) (netF g (curReFQ g) i)) (.mul (imF i) (netF g (curImFQ g) i))

/-- The reactive power bus `i` sends into the grid, as a formula.
Over `Rat`, the model's `reactiveF` (`reactiveFQ_eq`). -/
def reactiveFQ (i : Fin n) : Formula :=
  .sub (.mul (imF i) (netF g (curReFQ g) i)) (.mul (reF i) (netF g (curImFQ g) i))

/-- The first equation of bus `i`: `re = s₁` (slack) or `active = s₁`.
Over `Rat`, the model's `eq₁` (`eq₁Q_eq`). -/
def eq₁Q (kind : Fin n → BusKind) (i : Fin n) : Formula :=
  match kind i with
  | .slack => .sub (reF i) (.var (spec₁ i))
  | _ => .sub (activeFQ g i) (.var (spec₁ i))

/-- The second equation of bus `i`: `im = s₂` (slack), `reactive = s₂` (pq) or
`re² + im² = s₂` (pv). Over `Rat`, the model's `eq₂` (`eq₂Q_eq`). -/
def eq₂Q (kind : Fin n → BusKind) (i : Fin n) : Formula :=
  match kind i with
  | .slack => .sub (imF i) (.var (spec₂ i))
  | .pq => .sub (reactiveFQ g i) (.var (spec₂ i))
  | .pv => .sub (.add (.pow (reF i) 2) (.pow (imF i) 2)) (.var (spec₂ i))

/-- The `2n` equations: the first equation of each bus, then the second.
Over `Rat`, the model's `equations` (`equationsQ_eq`). -/
def equationsQ (kind : Fin n → BusKind) (k : Fin (2 * n)) : Formula :=
  if h : k.val < n then eq₁Q g kind ⟨k, h⟩ else eq₂Q g kind ⟨k - n, by omega⟩

variable {g}

end PowerFlow

end Englib

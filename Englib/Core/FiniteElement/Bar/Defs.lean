/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Defs

/-!
# Error bounds for finite elements on a bar (Prager–Synge): definitions

The definitions of `Englib.Core.FiniteElement.Bar` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Hypercircle

open Poly

/-- The model `−a u'' + c u = f` and the finite element values `U` at the nodes `x₀ … x_N`, with
the free constant `s0` of the balanced flux. -/
structure Bar where
  /-- Coefficient of `−u''` (stiffness `E A`, or conductance `k A`). -/
  a : Rat
  /-- Coefficient of `u` (an elastic support, or heat loss to the surroundings). -/
  c : Rat
  /-- The load, as a polynomial in `x`. -/
  f : List Rat
  /-- Number of elements. -/
  N : Nat
  /-- Node positions. -/
  x : Nat → Rat
  /-- Finite element values at the nodes. -/
  U : Nat → Rat
  /-- Value of the balanced flux at `x₀`. -/
  s0 : Rat

namespace Bar

variable (B : Bar)

/-- Slope of `u_h` on element `i`. -/
def slope (i : Nat) : Rat := (B.U (i + 1) - B.U i) / (B.x (i + 1) - B.x i)

/-- `u_h` on element `i`, as a polynomial. -/
def lin (i : Nat) : List Rat := [B.U i - B.slope i * B.x i, B.slope i]

/-- The required change of the flux on element `i`: `c u_h − f`. -/
def rhs (i : Nat) : List Rat := add (smul B.c (B.lin i)) (smul (-1) B.f)

/-- The balanced flux on element `i`: `σ' = c u_h − f`, and `σ` continuous from one element to
the next, starting from `s0` at `x₀`. -/
def sig : Nat → List Rat
  | 0 => add [B.s0 - evQ (anti (B.rhs 0)) (B.x 0)] (anti (B.rhs 0))
  | i + 1 => add [evQ (sig i) (B.x (i + 1)) - evQ (anti (B.rhs (i + 1))) (B.x (i + 1))]
      (anti (B.rhs (i + 1)))

/-- The mismatch `σ − a u_h'` on element `i`. -/
def res (i : Nat) : List Rat := add (B.sig i) [-(B.a * B.slope i)]

/-- The data are sound: at least one element, `x₀ = 0`, increasing nodes, `a > 0`, `c ≥ 0`. -/
def ok : Bool :=
  decide (0 < B.N) && decide (B.x 0 = 0) && decide (0 < B.a) && decide (0 ≤ B.c) &&
    (List.range B.N).all fun i => decide (B.x i < B.x (i + 1))

/-- The length of the bar. -/
def L : Rat := B.x B.N

/-- What `ok` says. -/
structure Facts : Prop where
  pos : 0 < B.N
  x0 : B.x 0 = 0
  a_pos : 0 < B.a
  c_nonneg : 0 ≤ B.c
  incr : ∀ i < B.N, B.x i < B.x (i + 1)

variable {B}

end Bar

end Hypercircle

end Englib

namespace Englib

namespace Hypercircle

open Poly

namespace Bar

variable (B : Bar)

/-- The bound `η² = Σᵢ ∫ (σ − a u_h')² / a`. Over `Rat`, the model's `eta2` (`eta2Q_eq`). -/
def eta2Q : Rat :=
  (List.ofFn fun (j : Fin B.N) => (fun i : Nat => integralQ (mul (B.res i) (B.res i)) (B.x i) (B.x
      (i + 1)) / B.a) j).sum

variable {B}

end Bar

end Hypercircle

end Englib

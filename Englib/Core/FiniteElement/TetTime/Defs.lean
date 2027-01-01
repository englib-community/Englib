/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tet.Defs

/-!
# Heat over time on tetrahedra, with a proved bound at every time: definitions

The definitions of `Englib.Core.FiniteElement.TetTime` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTet

/-- A result over time for `m ∂u/∂t − div (a ∇u) + c u = f` on a mesh of tetrahedra: the values at
the times `tm 0 = 0 < tm 1 < … < tm N`, on a straight line in between. -/
structure Evo where
  /-- The mesh, its coefficients `a`, `c` and `h`, the kinds of the faces and the fixed values. Its
  fields `f`, `uh`, `s` and `inflow` are not used. -/
  M : Mesh
  /-- Coefficient `m` of `∂u/∂t` (for heat, density times specific heat), per tetrahedron. -/
  m : Nat → Rat
  /-- Number of time steps. -/
  N : Nat
  /-- The times. -/
  tm : Nat → Rat
  /-- The approximate solution at time `tm i`, a polynomial per tetrahedron. -/
  U : Nat → Nat → Poly
  /-- The source at time `tm i`, a polynomial per tetrahedron (on a straight line in between). -/
  f : Nat → Nat → Poly
  /-- The inflow at time `tm i`, per tetrahedron and face, as `Mesh.inflow` (on a straight line in
  between). -/
  inflow : Nat → Nat → Nat → Rat
  /-- The flux at the start of step `i`, per tetrahedron: its parts along `x`, `y` and `z`. -/
  s0 : Nat → Nat → Poly × Poly × Poly
  /-- The flux at the end of step `i`, per tetrahedron. -/
  s1 : Nat → Nat → Poly × Poly × Poly
  /-- The true state at time 0, a polynomial per tetrahedron. -/
  u0 : Nat → Poly

namespace Evo

variable (E : Evo)

/-- The point at position `θ` on the straight line from `p` to `q`. -/
def lerp (θ : Rat) (p q : Poly) : Poly :=
  if θ = 0 then p else if θ = 1 then q else Poly3.add (Poly3.smul (1 - θ) p) (Poly3.smul θ q)

/-- Part `j` of a field given by its three parts. -/
def part (s : Poly × Poly × Poly) (j : Fin 3) : Poly :=
  if j = 0 then s.1 else if j = 1 then s.2.1 else s.2.2

/-- Length of step `i`. -/
def dt (i : Nat) : Rat := E.tm (i + 1) - E.tm i

/-- The rate of change of the approximate solution during step `i`. -/
def rate (i k : Nat) : Poly := Poly3.smul (1 / E.dt i) (Mesh.sub3 (E.U (i + 1) k) (E.U i k))

/-- `lerp` for a field given by its three parts. All three are computed before one is asked for. -/
def field (θ : Rat) (s t : Poly × Poly × Poly) (j : Fin 3) : Poly :=
  lerp θ (part s j) (part t j)

/-- The model at position `θ` of step `i` (0 at its start, 1 at its end), as a model without time:
the heat stored, `m ∂u_h/∂t`, is taken from the source. -/
def at_ (i : Nat) (θ : Rat) : Mesh :=
  { E.M with
    uh := fun k => lerp θ (E.U i k) (E.U (i + 1) k)
    f := fun k => Poly3.add (lerp θ (E.f i k) (E.f (i + 1) k)) (Poly3.smul (-E.m k) (E.rate i k))
    s := fun k => field θ (E.s0 i k) (E.s1 i k)
    inflow := fun k j => (1 - θ) * E.inflow i k j + θ * E.inflow (i + 1) k j }

/-- The same data, with the fluxes of step `i` computed once and kept (`tab_eq`). -/
def tab (i : Nat) : Evo :=
  let s0 := Par.tab E.M.n (E.s0 i)
  let s1 := Par.tab E.M.n (E.s1 i)
  { E with
    s0 := fun x => if x = i then s0.get else E.s0 x
    s1 := fun x => if x = i then s1.get else E.s1 x }

/-- The checks of step `i` (time moves on, and the fluxes at its two ends balance), and what it adds
to the bound, rounded up: the integral over the step of the static bound `η²` (Simpson's rule, exact
for a polynomial of degree 2). -/
def step (i : Nat) : Bool × Rat :=
  let F := E.tab i
  let A := (F.at_ i 0).tab
  let B := (F.at_ i 1).tab
  let C := (F.at_ i (1 / 2)).tab
  (decide (E.tm i < E.tm (i + 1)) && A.okPar && B.okPar,
    E.dt i / 6 * (A.eta2Par + 4 * C.eta2Par + B.eta2Par))

/-- The checks of step `i`. -/
def stepOk (i : Nat) : Bool := (E.step i).1

/-- What step `i` adds to the bound, rounded up. -/
def stepUp (i : Nat) : Rat := (E.step i).2

/-- The integral of `m (u₀ − u_h)²` at time 0 over tetrahedron `k`. -/
def startOn (k : Nat) : Rat :=
  let d := Mesh.sub3 (E.u0 k) (E.U 0 k)
  E.m k * E.M.mulOn k d d

/-- The bound at time 0, rounded up. -/
def startUp : Rat := Par.sum (fun k => HyperTri.Mesh.upBits (E.startOn k)) (List.range E.M.n)

/-- The checks that do not belong to a step: time starts at 0, and `m` is above 0. -/
def baseOk : Bool := decide (E.tm 0 = 0) && (List.range E.M.n).all fun k => decide (0 < E.m k)

/-- All the checks: of the start, and of every step. -/
structure Ok : Prop where
  base : E.baseOk = true
  step : ∀ i < E.N, E.stepOk i = true

/-- The constant polynomial `x`. -/
def const (x : Rat) : Poly := [[[x]]]

/-- The quantity `Σ wₖ ∫ u_h` at time `tm i`, with a weight `wₖ` per tetrahedron. -/
def quant (w : Nat → Rat) (i : Nat) : Rat :=
  Par.sum (fun k => if w k = 0 then 0 else w k * E.M.mulOn k (const 1) (E.U i k))
    (List.range E.M.n)

/-- `Σ ∫ wₖ² / m`: how much an error in the stored heat can change the quantity. -/
def gain (w : Nat → Rat) : Rat :=
  Par.sum (fun k => if w k = 0 then 0 else w k ^ 2 / E.m k * E.M.mulOn k (const 1) (const 1))
    (List.range E.M.n)

/-- With the squared bound `b` on the error, and the quantity `q` of the approximate solution, the
true quantity lies between `lo` and `hi`. -/
def goalOk (g b q lo hi : Rat) : Bool :=
  decide (lo ≤ q) && decide (q ≤ hi) && decide (g * b ≤ (q - lo) ^ 2) &&
    decide (g * b ≤ (hi - q) ^ 2)

end Evo

end HyperTet

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Check.Defs

/-!
# Finding new coordinates for a trajectory

For a system that swings, the trajectory checker needs new coordinates in which errors shrink
(`Englib.Core.ODE.Coord`). This file lets the checker find them itself, so the solver does not have
to.

The method:

1. Replace the system near its first state by a linear one, `x' = J x` (`J` from the slopes of the
   equations at that point).
2. Find a "bowl" `xᵀ M x` that the linear motion always runs down, as fast as possible: solve the
   Lyapunov equation `(J + α I)ᵀ M + M (J + α I) = −I` for the largest rate `α` that works (by
   halving), and keep a margin.
3. Split the bowl into squares, `M = L D Lᵀ`, and take `w = Q x` with `Q = √D Lᵀ`: then
   `xᵀ M x = |w|²`, so in `w` the bowl is plain distance, and distances shrink.
4. `P` is the exact inverse of `Q`.

Nothing here is trusted. The search runs in floating point; only `Q` is rounded to fractions and
`P` is its exact inverse. The checker then proves `P Q = I` and every step bound. A poor choice
only gives larger error bounds or a refusal.

## Main definitions

* `Cert.AutoCoord.find`: the coordinates `(P, Q)`, or why there are none.

## Tags

Lyapunov equation, change of coordinates, linearisation, differential equation
-/

@[expose] public section

namespace Englib.Cert.AutoCoord

/-- Fractions are rounded to whole multiples of `1 / scale` to keep them short. -/
def scale : Nat := 10 ^ 9

/-- `q` rounded to the nearest multiple of `1 / scale`. -/
def roundQ (q : Rat) : Rat := ((q * scale + 1 / 2).floor : Rat) / scale

/-- A square matrix of fractions, as a list of rows. -/
abbrev Mat := Array (Array Rat)

/-- Entry `(i, j)` of a matrix (0 outside). -/
def get (A : Mat) (i j : Nat) : Rat := (A.getD i #[]).getD j 0

/-- Solve `A x = b` by Gaussian elimination with exact fractions (`none` if `A` is singular). -/
def solve (A : Mat) (b : Array Rat) : Option (Array Rat) := Id.run do
  let m := b.size
  let mut a : Mat := Array.ofFn fun (i : Fin m) => (A.getD i #[]).push (b.getD i 0)
  for c in [0:m] do
    -- Find a row at or below `c` with a nonzero entry in column `c`.
    let mut piv := m
    for r in [c:m] do
      if piv = m ∧ get a r c ≠ 0 then piv := r
    if piv = m then return none
    let rowP := a.getD piv #[]
    a := (a.set! piv (a.getD c #[])).set! c rowP
    let p := get a c c
    for r in [0:m] do
      if r ≠ c then
        let f := get a r c / p
        if f ≠ 0 then
          let rowR := a.getD r #[]
          let rowC := a.getD c #[]
          a := a.set! r (Array.ofFn fun (k : Fin (m + 1)) => rowR.getD k 0 - f * rowC.getD k 0)
  return some (Array.ofFn fun (i : Fin m) => get a i m / get a i i)

/-- The inverse of a square matrix of size `n` (`none` if it is singular). -/
def inverse (n : Nat) (A : Mat) : Option Mat := do
  let cols ← (List.range n).mapM fun j =>
    solve A (Array.ofFn fun (i : Fin n) => if (i : Nat) = j then 1 else 0)
  pure (Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) => (cols.getD j #[]).getD i 0)

/-! ### The search, in floating point (nothing here needs to be exact) -/

/-- A square matrix of floating-point numbers, as a list of rows. -/
abbrev FMat := Array (Array Float)

/-- Entry `(i, j)` of a floating-point matrix (0 outside). -/
def fget (A : FMat) (i j : Nat) : Float := (A.getD i #[]).getD j 0

/-- A fraction as a floating-point number. -/
def toF (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- The entries of `Q` are whole multiples of `1 / qScale`: short fractions keep every later
computation fast (any invertible `Q` is correct; this only changes how good it is). -/
def qScale : Nat := 10 ^ 4

/-- A floating-point number rounded to a whole multiple of `1 / qScale` (0 if it is not finite).
-/
def ofF (x : Float) : Rat :=
  if x.isFinite then ((x * Float.ofNat qScale).round.toInt64.toInt : Rat) / qScale else 0

/-- Solve `A x = b` in floating point, choosing the largest pivot (`none` if `A` looks singular).
-/
def fsolve (A : FMat) (b : Array Float) : Option (Array Float) := Id.run do
  let m := b.size
  let mut a : FMat := Array.ofFn fun (i : Fin m) => (A.getD i #[]).push (b.getD i 0)
  for c in [0:m] do
    let mut piv := c
    for r in [c:m] do
      if (fget a r c).abs > (fget a piv c).abs then piv := r
    if (fget a piv c).abs < 1e-300 then return none
    let rowP := a.getD piv #[]
    a := (a.set! piv (a.getD c #[])).set! c rowP
    let p := fget a c c
    for r in [0:m] do
      if r ≠ c then
        let f := fget a r c / p
        if f != 0 then
          let rowR := a.getD r #[]
          let rowC := a.getD c #[]
          a := a.set! r (Array.ofFn fun (k : Fin (m + 1)) => rowR.getD k 0 - f * rowC.getD k 0)
  return some (Array.ofFn fun (i : Fin m) => fget a i m / fget a i i)

/-- Solve `(J + α I)ᵀ M + M (J + α I) = −I` for a symmetric `M` (`n²` unknowns, row by row). -/
def lyapunov (n : Nat) (J : FMat) (α : Float) : Option FMat := do
  let Js (i j : Nat) : Float := fget J i j + if i = j then α else 0
  -- Equation `(i, j)`: `Σₖ Js k i · M k j + Σₖ M i k · Js k j = −[i = j]`.
  let A : FMat := Array.ofFn fun (e : Fin (n * n)) =>
    let i := (e : Nat) / n
    let j := (e : Nat) % n
    Array.ofFn fun (u : Fin (n * n)) =>
      let a := (u : Nat) / n
      let b := (u : Nat) % n
      (if b = j then Js a i else 0) + (if a = i then Js b j else 0)
  let rhs : Array Float := Array.ofFn fun (e : Fin (n * n)) =>
    if (e : Nat) / n = (e : Nat) % n then -1 else 0
  let v ← fsolve A rhs
  pure (Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) =>
    ((v.getD (i * n + j) 0) + (v.getD (j * n + i) 0)) / 2)

/-- Split a symmetric matrix as `M = L D Lᵀ` (`L` with ones on its diagonal); `none` unless every
entry of `D` is clearly above 0 (the bowl must hold). -/
def ldl (n : Nat) (M : FMat) : Option (FMat × Array Float) := Id.run do
  let big := M.foldl (fun m row => row.foldl (fun m v => max m v.abs) m) 0
  let mut L : FMat := Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) =>
    if i = j then (1 : Float) else 0
  let mut D : Array Float := Array.replicate n 0
  for j in [0:n] do
    let mut d := fget M j j
    for k in [0:j] do d := d - fget L j k * fget L j k * D.getD k 0
    if !(d > 1e-12 * big) then return none
    D := D.set! j d
    for i in [j + 1:n] do
      let mut s := fget M i j
      for k in [0:j] do s := s - fget L i k * fget L j k * D.getD k 0
      L := L.set! i ((L.getD i #[]).set! j (s / d))
  return some (L, D)

/-- The bowl for `J + α I`, split as `L D Lᵀ`; `none` when there is none (the motion of `J` does
not die out at rate `α`). -/
def bowl (n : Nat) (J : FMat) (α : Float) : Option (FMat × Array Float) := do
  let M ← lyapunov n J α
  ldl n M

/-- The linear system near the state `y` at time `t`, with the middle of each parameter range:
`J i j` is the middle of the slope range of equation `i` in value `j`. -/
def jacobian (n : Nat) (fs : Fin n → Formula) (params : Array (Interval Rat)) (t : Rat)
    (y : Fin n → Rat) : Except String FMat := do
  let pm := params.map fun I => Interval.constQ ((I.lo + I.hi) / 2)
  let bx := ODECheck.box n y y (Interval.constQ t) pm
  let rows ← (List.finRange n).mapM fun i => (List.finRange n).mapM fun j =>
    match Formula.slopeQ bx j.val (fs i) with
    | some S => pure (toF ((S.lo + S.hi) / 2))
    | none => throw s!"findCoordinates: equation {i} has no slope in value {j} at the first state"
  pure (rows.map List.toArray).toArray

/-- How much of the fastest rate found is used: a margin, so that nearby systems (other parameter
values, other states) still shrink. -/
def margin : Float := 0.7

/-- **The new coordinates** `(P, Q)` for the system near its first state, or why there are none.
The bowl is chosen so that errors die out nearly as fast as the slowest motion of the linear
system: the fastest rate `α` with a bowl for `J + α I` is searched by halving, and `margin · α` is
used. `Q = √D Lᵀ` is rounded to fractions, and `P` is its exact inverse. -/
def find (n : Nat) (fs : Fin n → Formula) (params : Array (Interval Rat)) (t : Rat)
    (y : Fin n → Rat) : Except String (Mat × Mat) := do
  let J ← jacobian n fs params t y
  if (bowl n J 0).isNone then
    throw "findCoordinates: the linear system near the first state does not settle (no \
      shrinking measure found); give coordinates instead, or use shorter runs"
  -- No rate is above the sum of the sizes of the entries of `J` (plus 1).
  let mut lo : Float := 0
  let mut hi : Float := J.foldl (fun m row => row.foldl (fun m v => m + v.abs) m) 1
  for _ in [0:50] do
    let mid := (lo + hi) / 2
    if (bowl n J mid).isSome then lo := mid else hi := mid
  let some (L, D) := bowl n J (margin * lo)
    | throw "findCoordinates: no shrinking measure found; give coordinates instead"
  -- Scale so that the largest entry of `Q` is about 1.
  let Q0 : FMat := Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) =>
    (D.getD i 0).sqrt * fget L j i
  let big := Q0.foldl (fun m row => row.foldl (fun m v => max m v.abs) m) 0
  let Q : Mat := Q0.map fun row => row.map fun v => ofF (v / big)
  let some P := inverse n Q
    | throw "findCoordinates: the coordinates found cannot be inverted"
  pure (P, Q)

end Englib.Cert.AutoCoord

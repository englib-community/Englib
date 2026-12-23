/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Error.Defs

/-!
# Rounding in Cholesky's method: definitions

The definitions of `Englib.Core.Float.Cholesky` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Float

/-- A step of a program with square roots: a step `fl(fl(b − Σ lₖ xₖ) / d)` of
`Float.SlpStep`, or `fl(√x)` of the value at a place. -/
inductive CStep where
  /-- `fl(fl(b − Σ lₖ xₖ) / d)`. -/
  | lin (s : SlpStep)
  /-- `fl(√x)`, `x` the value at the place `p`. -/
  | root (p : Nat)

/-- `(z, δ)` with `z = ⌊√a · 2ᵏ⌋ / 2ᵏ` (about 64 significant bits) and `δ = 2⁻ᵏ`: for `a ≥ 0`,
`z ≤ √a < z + δ`. The checker does not rely on it: it checks `z² ≤ a ≤ (z + δ)²`. -/
def sqrtNear (a : Rat) : Rat × Rat :=
  let k : Nat := (64 + (a.den.log2 : Int) / 2 - (a.num.natAbs.log2 : Int) / 2).toNat
  let s : Nat := 2 ^ k
  ((Nat.sqrt (a * ((s * s : Nat) : Rat)).floor.toNat : Rat) / s, 1 / (s : Rat))

/-- The step `fl(√x̂)` on a store of `(reference value, error bound)`, `x̂` the computed value at
`p`: a reference `z` near `√v` (`v` the reference value at `p`, `x̂` within `e` of it) and a
bound on the distance from the computed root to `z`: `u S + eta` (the rounding, `S ≥ √(v + e)`),
`e / (z + z')` (from `√x̂` to `√v`: `|√x̂ − √v| = |x̂ − v| / (√x̂ + √v)`, `z' ≤ √(v − e)`) and `δ`
(from `√v` to `z`). `none` unless `v − e > 0` (so the computed `x̂` is positive) and `S` does not
overflow. -/
def rootStep (F : Fmt) (st : Array (Rat × Rat)) (p : Nat) : Option (Rat × Rat) :=
  let v := (st.getD p (0, 0)).1
  let e := (st.getD p (0, 0)).2
  let z := (sqrtNear v).1
  let δ := (sqrtNear v).2
  let z' := (sqrtNear (v - e)).1
  let S := (sqrtNear (v + e)).1 + (sqrtNear (v + e)).2
  if 0 < z ∧ 0 ≤ δ ∧ z * z ≤ v ∧ v ≤ (z + δ) * (z + δ) ∧ 0 < v - e ∧ 0 ≤ z' ∧ z' * z' ≤ v - e ∧
      v + e ≤ S * S ∧ 0 ≤ S ∧ S ≤ F.max then
    some (z, upQ (F.u * S + F.eta + e / (z + z') + δ))
  else none

/-- One step on a store of `(reference value, error bound)`. A step of `Float.slpStep` gives an
exact value; it is rounded up (`upQ`) to keep the fractions short, its error bound growing by
the difference. -/
def cStep (F : Fmt) (st : Array (Rat × Rat)) : CStep → Option (Rat × Rat)
  | .lin s => (slpStep F st s).map fun q => (upQ q.1, upQ (q.2 + (upQ q.1 - q.1)))
  | .root p => rootStep F st p

/-- The steps of a program in turn, each value pushed on the store. -/
def cRun (F : Fmt) : Array (Rat × Rat) → List CStep → Option (Array (Rat × Rat))
  | st, [] => some st
  | st, s :: rest => (cStep F st s).bind fun q => cRun F (st.push q) rest

/-- The program of `A x = b`, `A` symmetric positive definite, by Cholesky's method `A = L Lᵀ`
(`L` lower triangular with a positive diagonal, row by row, no pivoting), then `L y = b` and
`Lᵀ x = y`. Only the entries of `A` on and below the diagonal are read. The store starts with
`A` (row by row, place `i n + j`), `b` (place `n² + i`) and `1` (place `n² + n`). Each diagonal
entry is `√sᵢ`, `sᵢ = fl(aᵢᵢ − Σⱼ lᵢⱼ²)` (as a step dividing by `1`, which a computation without
the division also satisfies). Returns the steps and the places of the unknowns `x`. -/
def cholProgram (n : Nat) : List CStep × Array Nat := Id.run do
  let one := n * n + n
  let mut next := one + 1
  let mut L : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  let mut steps : Array CStep := #[]
  let get := fun (M : Array (Array Nat)) (i j : Nat) => (M.getD i #[]).getD j 0
  for i in [0:n] do
    for j in [0:i] do
      steps := steps.push (.lin ⟨i * n + j, (List.range j).map fun m => (get L i m, get L j m),
        get L j j⟩)
      L := L.modify i (·.set! j next)
      next := next + 1
    steps := steps.push (.lin ⟨i * n + i, (List.range i).map fun m => (get L i m, get L i m),
      one⟩)
    steps := steps.push (.root next)
    L := L.modify i (·.set! i (next + 1))
    next := next + 2
  let mut Y : Array Nat := Array.replicate n 0
  for i in [0:n] do
    steps := steps.push (.lin ⟨n * n + i, (List.range i).map fun j => (get L i j, Y.getD j 0),
      get L i i⟩)
    Y := Y.set! i next
    next := next + 1
  let mut X : Array Nat := Array.replicate n 0
  for k in [0:n] do
    let i := n - 1 - k
    steps := steps.push (.lin ⟨Y.getD i 0, (List.range (n - 1 - i)).map fun t =>
      (get L (i + 1 + t) i, X.getD (i + 1 + t) 0), get L i i⟩)
    X := X.set! i next
    next := next + 1
  return (steps.toList, X)

/-- The exact values of a program without square roots: each step pushes
`(b − Σ lₖ xₖ) / d`. -/
def slpVals : Array Rat → List SlpStep → Array Rat
  | h, [] => h
  | h, s :: rest =>
    let g := fun i => h.getD i 0
    slpVals (h.push ((g s.b - (s.terms.map fun p => g p.1 * g p.2).sum) / g s.d)) rest

/-- The exact solution of `A x = b` by Gaussian elimination without pivoting (the program of
`Float.luProgram`, run in exact fractions); correct only if `luSolves` accepts it. -/
def exactSolve (A : List (List Rat)) (b : List Rat) : List Rat :=
  let h := slpVals (A.flatten ++ b ++ [1]).toArray (luProgram b.length).1
  (luProgram b.length).2.toList.map fun i => h.getD i 0

/-- For `A x = b` (`A` symmetric positive definite) by Cholesky's method and substitution: the
exact solution `x` and a bound on the error of every computed unknown, or `none`. The bound is
that of the checker's program (from its reference values) plus the distance from those to `x`;
`none` if `x` does not solve the system, or if a condition fails (a computed `sᵢ` may not be
positive, a divisor may be near zero, an intermediate result may overflow). -/
def cholErrUp (F : Fmt) (A : List (List Rat)) (b : List Rat) : Option (List Rat × Rat) :=
  let n := b.length
  let x := exactSolve A b
  if 0 ≤ F.u ∧ 0 ≤ F.eta ∧ A.length = n ∧ A.all (·.length = n) = true ∧ luSolves A b x = true then
    (cRun F (luStore A b) (cholProgram n).1).map fun st =>
      (x, ((cholProgram n).2.toList.zip x).foldl
        (fun m p => max m (upQ ((st.getD p.1 (0, 0)).2 + qabs ((st.getD p.1 (0, 0)).1 - p.2))))
        0)
  else none

end Float

end Englib

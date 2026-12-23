/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Defs

/-!
# Rounding errors of common algorithms: definitions

The definitions of `Englib.Core.Float.Error` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib. Each computes a
bound on the rounding error of an algorithm in a format, or `none` when a condition of the
bound fails (an intermediate result may overflow, or the factor `1 / (1 − k u)` is undefined).
The bounds are rounded up (`upQ`) at each step, so that the numbers stay short; the theorems
show that each is at least the exact bound.
-/

@[expose] public section

namespace Englib

namespace Float

/-- `Σ |t|`, rounded up at each step. -/
def absSumUp (ts : List Rat) : Rat := ts.foldl (fun s t => upQ (s + qabs t)) 0

/-- `upQ (1 / (1 − k u))`, at least `(1 + u)^k` when `k u < 1`. -/
def powUp (F : Fmt) (k : Nat) : Rat := upQ (1 / (1 - k * F.u))

/-- A bound on the error of a sum of the terms `ts`, in any order and grouping: with `n` terms,
`A ≥ Σ |t|` and `P ≥ (1 + u)^(n−1)`, `(P − 1) A + (n − 1) P eta`. `none` without a term, or if
a partial sum may overflow. -/
def sumErrUp (F : Fmt) (ts : List Rat) : Option Rat :=
  let n := ts.length
  let A := absSumUp ts
  let P := powUp F (n - 1)
  if 0 < n ∧ 0 ≤ F.u ∧ 0 ≤ F.eta ∧ ((n - 1 : Nat) : Rat) * F.u < 1 ∧
      P * (A + ((n - 1 : Nat) : Rat) * F.eta) ≤ F.max then
    some ((P - 1) * A + ((n - 1 : Nat) : Rat) * P * F.eta)
  else none

/-- A bound on the error of the dot product of `a` and `b` (the same length `n`), each product
rounded (or exact, as in a fused multiply-add), summed in any order: with `A ≥ Σ |aᵢ bᵢ|` and
`P ≥ (1 + u)^(n−1)`, `(P − 1)((1 + u) A + n eta) + (n − 1) P eta + u A + n eta`. `none` if the
lengths differ, without a term, or if a product or a partial sum may overflow. -/
def dotErrUp (F : Fmt) (a b : List Rat) : Option Rat :=
  let ts := List.zipWith (· * ·) a b
  let n := ts.length
  let A := absSumUp ts
  let P := powUp F (n - 1)
  if a.length = b.length ∧ 0 < n ∧ 0 ≤ F.u ∧ 0 ≤ F.eta ∧ ((n - 1 : Nat) : Rat) * F.u < 1 ∧
      ts.all (fun t => decide (qabs t ≤ F.max)) = true ∧
      P * ((1 + F.u) * A + n * F.eta + ((n - 1 : Nat) : Rat) * F.eta) ≤ F.max then
    some ((P - 1) * ((1 + F.u) * A + n * F.eta) + ((n - 1 : Nat) : Rat) * P * F.eta +
      F.u * A + n * F.eta)
  else none

/-- Horner's rule on the coefficients `as` (from `a₀`) at `x`, step by step from the leading
coefficient: for each suffix, bounds `Q ≥ Σ |aᵢ| |x|ⁱ` and `e` on the part of the error due to
`eta`, if that step's intermediate results cannot overflow. -/
def hornerScan (F : Fmt) (x : Rat) : List Rat → Option (Rat × Rat)
  | [] => none
  | [a] => if qabs a ≤ F.max then some (qabs a, 0) else none
  | a :: b :: bs => (hornerScan F x (b :: bs)).bind fun p =>
      let j := bs.length + 1
      let Q := upQ (qabs a + qabs x * p.1)
      let e := upQ ((1 + F.u) ^ 2 * qabs x * p.2 + (2 + F.u) * F.eta)
      if ((2 * j : Nat) : Rat) * F.u < 1 ∧ powUp F (2 * j) * Q + e ≤ F.max then some (Q, e)
      else none

/-- A bound on the error of Horner's rule for the polynomial of coefficients `as` (from `a₀`)
at `x`, with or without fused multiply-add: `(P − 1) Q + e`, with `P ≥ (1 + u)^(2n)`, `n` the
degree. `none` if a condition fails. -/
def hornerErrUp (F : Fmt) (x : Rat) (as : List Rat) : Option Rat :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta then
    (hornerScan F x as).map fun p => (powUp F (2 * (as.length - 1)) - 1) * p.1 + p.2
  else none

/-- One row of a triangular solve, `x = fl(fl(b − Σ lⱼ xⱼ) / d)`, given bounds `(Xⱼ, eⱼ)` on
the unknowns already computed (`|x̂ⱼ| ≤ Xⱼ`, `|x̂ⱼ − xⱼ| ≤ eⱼ`, newest first, aligned with
`row`): the bounds `(X, e)` of the new unknown, or `none` if a condition fails. With
`A ≥ |b| + Σ |lⱼ| Xⱼ`, `n` the number of products and `P ≥ (1 + u)^n`, the residual of the
row is at most `R = E + u (A + E) + eta |d|` (`E` the bound of the sum), so
`|x̂ − x| ≤ (R + Σ |lⱼ| eⱼ) / |d|`. -/
def triStep (F : Fmt) (row : List Rat) (d b : Rat) (ps : List (Rat × Rat)) :
    Option (Rat × Rat) :=
  let Xs := ps.map Prod.fst
  let es := ps.map Prod.snd
  let n := row.length
  let A := upQ (qabs b + absSumUp (List.zipWith (· * ·) row Xs))
  let P := powUp F n
  let E := (P - 1) * ((1 + F.u) * A + ((n + 1 : Nat) : Rat) * F.eta) +
    (n : Rat) * P * F.eta + F.u * A + ((n + 1 : Nat) : Rat) * F.eta
  let R := E + F.u * (A + E) + F.eta * qabs d
  if row.length = ps.length ∧ d ≠ 0 ∧ (n : Rat) * F.u < 1 ∧ qabs b ≤ F.max ∧
      (List.zipWith (· * ·) row Xs).all (fun t => decide (qabs t ≤ F.max)) = true ∧
      P * ((1 + F.u) * A + ((n + 1 : Nat) : Rat) * F.eta + (n : Rat) * F.eta) ≤ F.max ∧
      (A + E) / qabs d ≤ F.max then
    some (upQ ((1 + F.u) * (A + E) / qabs d + F.eta),
      upQ ((R + absSumUp (List.zipWith (· * ·) row es)) / qabs d))
  else none

/-- A triangular solve, row by row, the last row solved first in the list (each row: the
coefficients of the unknowns already computed, newest first, the diagonal and the right-hand
side): the bounds `(X, e)` of every unknown, newest first, or `none`. -/
def triScan (F : Fmt) : List (List Rat × Rat × Rat) → Option (List (Rat × Rat))
  | [] => some []
  | (row, d, b) :: rows => (triScan F rows).bind fun ps => (triStep F row d b ps).map (· :: ps)

/-- A bound on the error of every unknown of a triangular solve (`triScan`), the largest `e`. -/
def triErrUp (F : Fmt) (rows : List (List Rat × Rat × Rat)) : Option Rat :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta then
    (triScan F rows).map fun ps => ps.foldl (fun m p => max m p.2) 0
  else none

/-- The rows of forward substitution for the lower triangular matrix `L` (rows top to bottom)
and the right-hand side `b`, in the form of `triScan`: the last row first, each row's
coefficients newest first. -/
def lowerRows (L : List (List Rat)) (b : List Rat) : List (List Rat × Rat × Rat) :=
  ((List.zip L b).zipIdx.map fun ((r, bi), i) => ((r.take i).reverse, r.getD i 0, bi)).reverse

/-- The rows of back substitution for the upper triangular matrix `U` (rows top to bottom) and
the right-hand side `b`, in the form of `triScan`: the first row last solved, so first in the
list, each row's coefficients newest first (from the diagonal outwards). -/
def upperRows (U : List (List Rat)) (b : List Rat) : List (List Rat × Rat × Rat) :=
  (List.zip U b).zipIdx.map fun ((r, bi), i) => (r.drop (i + 1), r.getD i 0, bi)

/-! ### Straight-line programs: factorizations and solves -/

/-- One step of a straight-line program over a store of values,
`z = fl(fl(b − Σ lₖ xₖ) / d)`: `b`, `d` and each pair `(lₖ, xₖ)` given by their places in the
store (a missing place reads `0`). A division by `1` stands for no division. -/
structure SlpStep where
  /-- The place of `b`. -/
  b : Nat
  /-- The places of the pairs `(lₖ, xₖ)`. -/
  terms : List (Nat × Nat)
  /-- The place of `d`. -/
  d : Nat

/-- The bound on the rounding error of a sum of `n + 1` terms of absolute values at most `A`,
`P ≥ (1 + u)^n` (as in `rsumErr`). -/
def stepE (F : Fmt) (n : Nat) (A P : Rat) : Rat :=
  (P - 1) * ((1 + F.u) * A + ((n + 1 : Nat) : Rat) * F.eta) + (n : Rat) * P * F.eta +
    F.u * A + ((n + 1 : Nat) : Rat) * F.eta

/-- One step on a store of `(exact value, error bound)`: the exact value of the step and a
bound on the error of its computed value, or `none` if a condition fails (the divisor may be
near zero, or an intermediate result may overflow). The computed operands are within their
errors of the exact ones, so `|b̂| ≤ |b| + e_b`, `|l̂ x̂| ≤ (|l| + e_l)(|x| + e_x)`,
`|d̂| ≥ |d| − e_d > 0`. -/
def slpStep (F : Fmt) (st : Array (Rat × Rat)) (s : SlpStep) : Option (Rat × Rat) :=
  let g := fun i => st.getD i (0, 0)
  let b := g s.b
  let d := g s.d
  let ps := s.terms.map fun p => (g p.1, g p.2)
  let n := ps.length
  let mags := ps.map fun p => (qabs p.1.1 + p.1.2) * (qabs p.2.1 + p.2.2)
  let errs := ps.map fun p => (qabs p.1.1 + p.1.2) * p.2.2 + p.1.2 * qabs p.2.1
  let A := upQ (qabs b.1 + b.2 + absSumUp mags)
  let P := powUp F n
  let E := stepE F n A P
  let lo := qabs d.1 - d.2
  let R := E + F.u * (A + E) + F.eta * (qabs d.1 + d.2)
  let X := upQ ((1 + F.u) * (A + E) / lo + F.eta)
  if 0 < lo ∧ (n : Rat) * F.u < 1 ∧ qabs b.1 + b.2 ≤ F.max ∧
      mags.all (fun t => decide (t ≤ F.max)) = true ∧
      P * ((1 + F.u) * A + ((n + 1 : Nat) : Rat) * F.eta + (n : Rat) * F.eta) ≤ F.max ∧
      (A + E) / lo ≤ F.max then
    some ((b.1 - (ps.map fun p => p.1.1 * p.2.1).sum) / d.1,
      upQ ((d.2 * X + R + b.2 + absSumUp errs) / qabs d.1))
  else none

/-- The steps of a program in turn, each value pushed on the store. -/
def slpRun (F : Fmt) : Array (Rat × Rat) → List SlpStep → Option (Array (Rat × Rat))
  | st, [] => some st
  | st, s :: rest => (slpStep F st s).bind fun q => slpRun F (st.push q) rest

/-- The program of `A x = b` by LU factorization (Doolittle, no pivoting: give the rows in the
order of the pivots), then forward and back substitution, for an `n × n` matrix. The store
starts with `A` (row by row, place `i n + j`), `b` (place `n² + i`) and `1` (place `n² + n`).
Returns the steps and the places of the unknowns `x`. -/
def luProgram (n : Nat) : List SlpStep × Array Nat := Id.run do
  let one := n * n + n
  let mut next := one + 1
  let mut L : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  let mut U : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  let mut steps : Array SlpStep := #[]
  let get := fun (M : Array (Array Nat)) (i j : Nat) => (M.getD i #[]).getD j 0
  for k in [0:n] do
    for j in [k:n] do
      steps := steps.push ⟨k * n + j, (List.range k).map fun m => (get L k m, get U m j), one⟩
      U := U.modify k (·.set! j next)
      next := next + 1
    for i in [k+1:n] do
      steps := steps.push
        ⟨i * n + k, (List.range k).map fun m => (get L i m, get U m k), get U k k⟩
      L := L.modify i (·.set! k next)
      next := next + 1
  let mut Y : Array Nat := Array.replicate n 0
  for i in [0:n] do
    steps := steps.push ⟨n * n + i, (List.range i).map fun j => (get L i j, Y.getD j 0), one⟩
    Y := Y.set! i next
    next := next + 1
  let mut X : Array Nat := Array.replicate n 0
  for r in [0:n] do
    let i := n - 1 - r
    steps := steps.push ⟨Y.getD i 0,
      (List.range r).map fun t => (get U i (i + 1 + t), X.getD (i + 1 + t) 0), get U i i⟩
    X := X.set! i next
    next := next + 1
  return (steps.toList, X)

/-- The store of the inputs of `luProgram`, each exact (error `0`). -/
def luStore (A : List (List Rat)) (b : List Rat) : Array (Rat × Rat) :=
  ((A.flatten ++ b ++ [1]).map fun v => (v, 0)).toArray

/-- A program run from the store `st`: the exact values at the places `X` and a bound on all
their errors, or `none`. -/
def progErrUp (F : Fmt) (st : Array (Rat × Rat)) (prog : List SlpStep) (X : Array Nat) :
    Option (List Rat × Rat) :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta then
    (slpRun F st prog).map fun st' =>
      (X.toList.map fun i => (st'.getD i (0, 0)).1,
        X.toList.foldl (fun m i => max m (st'.getD i (0, 0)).2) 0)
  else none

/-- For `A x = b` (`A` square, rows top to bottom) solved by LU factorization and substitution:
the exact solution and a bound on the error of every computed unknown, or `none`. The checker
also checks that the exact values solve `A x = b` (`luSolves`). -/
def luErrUp (F : Fmt) (A : List (List Rat)) (b : List Rat) : Option (List Rat × Rat) :=
  if A.length = b.length ∧ A.all (·.length = b.length) = true then
    progErrUp F (luStore A b) (luProgram b.length).1 (luProgram b.length).2
  else none

/-- The program of `A x = b`, `A` symmetric, by the factorization `A = L D Lᵀ` (`L` with ones on
its diagonal, `D` diagonal, no pivoting), then `L y = b`, `D z = y` and `Lᵀ x = z`. Only the
entries of `A` on and below the diagonal are read. The store starts with `A`, `b`, `1`, `0`
and `−1` (places `n² + n` to `n² + n + 2`); `wₖₘ = lₖₘ dₘ` is computed once, as
`(0 − lₖₘ dₘ) / (−1)` (a sign change, no rounding). Returns the steps and the places of `x`. -/
def ldltProgram (n : Nat) : List SlpStep × Array Nat := Id.run do
  let one := n * n + n
  let zer := one + 1
  let mone := one + 2
  let mut next := one + 3
  let mut L : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  let mut W : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  let mut D : Array Nat := Array.replicate n 0
  let mut steps : Array SlpStep := #[]
  let get := fun (M : Array (Array Nat)) (i j : Nat) => (M.getD i #[]).getD j 0
  for k in [0:n] do
    for m in [0:k] do
      steps := steps.push ⟨zer, [(get L k m, D.getD m 0)], mone⟩
      W := W.modify k (·.set! m next)
      next := next + 1
    steps := steps.push ⟨k * n + k, (List.range k).map fun m => (get L k m, get W k m), one⟩
    D := D.set! k next
    next := next + 1
    for i in [k+1:n] do
      steps := steps.push
        ⟨i * n + k, (List.range k).map fun m => (get L i m, get W k m), D.getD k 0⟩
      L := L.modify i (·.set! k next)
      next := next + 1
  let mut Y : Array Nat := Array.replicate n 0
  for i in [0:n] do
    steps := steps.push ⟨n * n + i, (List.range i).map fun j => (get L i j, Y.getD j 0), one⟩
    Y := Y.set! i next
    next := next + 1
  let mut Z : Array Nat := Array.replicate n 0
  for i in [0:n] do
    steps := steps.push ⟨Y.getD i 0, [], D.getD i 0⟩
    Z := Z.set! i next
    next := next + 1
  let mut X : Array Nat := Array.replicate n 0
  for r in [0:n] do
    let i := n - 1 - r
    steps := steps.push ⟨Z.getD i 0,
      (List.range r).map fun t => (get L (i + 1 + t) i, X.getD (i + 1 + t) 0), one⟩
    X := X.set! i next
    next := next + 1
  return (steps.toList, X)

/-- The store of the inputs of `ldltProgram`, each exact (error `0`). -/
def ldltStore (A : List (List Rat)) (b : List Rat) : Array (Rat × Rat) :=
  ((A.flatten ++ b ++ [1, 0, -1]).map fun v => (v, 0)).toArray

/-- For `A x = b`, `A` symmetric, solved by `L D Lᵀ` factorization and substitution: the exact
solution and a bound on the error of every computed unknown, or `none`. -/
def ldltErrUp (F : Fmt) (A : List (List Rat)) (b : List Rat) : Option (List Rat × Rat) :=
  if A.length = b.length ∧ A.all (·.length = b.length) = true then
    progErrUp F (ldltStore A b) (ldltProgram b.length).1 (ldltProgram b.length).2
  else none

/-- `A x = b` holds exactly, row by row. -/
def luSolves (A : List (List Rat)) (b x : List Rat) : Bool :=
  A.length = b.length && (List.zip A b).all fun (r, bi) =>
    r.length = x.length && (List.zipWith (· * ·) r x).sum == bi

/-! ### Recurrences: error accumulated over the steps of a loop -/

/-- The bound on the rounding error of a dot product of `n` terms whose absolute values sum to at
most `S`, in any order, products rounded or fused (as `dotErrUp`). -/
def dotDelta (F : Fmt) (n : Nat) (S : Rat) : Rat :=
  let P := powUp F (n - 1)
  (P - 1) * ((1 + F.u) * S + n * F.eta) + ((n - 1 : Nat) : Rat) * P * F.eta + F.u * S +
    n * F.eta

/-- One row of `x' = A x + B u` (`ra` the row of `A`, `rb` of `B`), computed as a dot product
with `|x̂ⱼ| ≤ X`, `|x̂ⱼ − xⱼ| ≤ E` and `|uⱼ| ≤ U`: bounds on `|x̂'|` and on its error, or `none`
if a product or a partial sum may overflow. -/
def recRow (F : Fmt) (ra rb : List Rat) (X E U : Rat) : Option (Rat × Rat) :=
  let n := ra.length + rb.length
  let a := absSumUp ra
  let S := upQ (a * X + absSumUp rb * U)
  let d := dotDelta F n S
  if 0 < n ∧ ((n - 1 : Nat) : Rat) * F.u < 1 ∧
      ra.all (fun c => decide (qabs c * X ≤ F.max)) = true ∧
      rb.all (fun c => decide (qabs c * U ≤ F.max)) = true ∧
      powUp F (n - 1) * ((1 + F.u) * S + n * F.eta + ((n - 1 : Nat) : Rat) * F.eta) ≤ F.max then
    some (upQ (S + d), upQ (d + a * E))
  else none

/-- One step of `x' = A x + B u`, all rows: the largest bounds on `|x̂'|` and on its error, or
`none`. -/
def recStepUp (F : Fmt) : List (List Rat) → List (List Rat) → Rat → Rat → Rat →
    Option (Rat × Rat)
  | [], [], _, _, _ => some (0, 0)
  | ra :: A, rb :: B, X, E, U => (recRow F ra rb X E U).bind fun q =>
      (recStepUp F A B X E U).map fun r => (max q.1 r.1, max q.2 r.2)
  | _, _, _, _, _ => none

/-- `k` more steps from the bounds `X`, `E`: the largest error bound met, at least `m`. -/
def recHorizon (F : Fmt) (A B : List (List Rat)) (U : Rat) :
    Nat → Rat → Rat → Rat → Option Rat
  | 0, _, _, m => some m
  | k + 1, X, E, m => (recStepUp F A B X E U).bind fun q =>
      recHorizon F A B U k q.1 q.2 (max m q.2)

/-- The largest absolute value of the entries, at least `0`. -/
def maxAbs (xs : List Rat) : Rat := xs.foldl (fun m x => max m (qabs x)) 0

/-- `x_{k+1} = A x_k + B u_k` from `x₀`, inputs `|u| ≤ U`, computed in `F`: the checker's bound
on the error of the state at every step up to `steps`, or, without `steps`, at every step for
ever, given a bound `X` on the computed state and the claimed bound `E` (one step must keep
`|x̂| ≤ X` and the error at most `E`). `none` if a condition fails. -/
def recErrUp (F : Fmt) (A B : List (List Rat)) (x0 : List Rat) (U : Rat) (steps : Option Nat)
    (X E : Rat) : Option Rat :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta ∧ 0 ≤ U ∧ A.length = x0.length ∧ B.length = x0.length ∧
      A.all (·.length = x0.length) = true ∧
      B.all (·.length = (B.headD []).length) = true then
    match steps with
    | some k => recHorizon F A B U k (maxAbs x0) 0 0
    | none =>
      if 0 ≤ X ∧ 0 ≤ E ∧ maxAbs x0 ≤ X then
        (recStepUp F A B X E U).bind fun q => if q.1 ≤ X ∧ q.2 ≤ E then some E else none
      else none
  else none

end Float

end Englib

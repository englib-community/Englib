/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Error.Defs
public import Englib.Core.MatQ.Defs

/-!
# Rounding in linear loops that contract over several steps: definitions

The definitions of `Englib.Core.Float.Loop` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Float

/-- The `n × m` matrix of a list of rows (a missing entry reads `0`). -/
def matOf (n m : Nat) (A : List (List Rat)) : Fin n → Fin m → Rat :=
  fun i j => (A.getD i []).getD j 0

/-- The vector of a list (a missing entry reads `0`). -/
def vecOf (n : Nat) (x : List Rat) : Fin n → Rat := fun i => x.getD i 0

/-- The largest of `f i`, at least `0`. -/
def maxFin (n : Nat) (f : Fin n → Rat) : Rat := (List.finRange n).foldl (fun m i => max m (f i)) 0

/-- The entries of an `n × m` matrix, row by row, computed once. -/
def arrOf (n m : Nat) (f : Fin n → Fin m → Rat) : Array (Array Rat) :=
  Array.ofFn fun i => Array.ofFn fun j => f i j

/-- The matrix of stored entries (a missing entry reads `0`). -/
def atArr {n m : Nat} (M : Array (Array Rat)) : Fin n → Fin m → Rat :=
  fun i j => (M.getD i #[]).getD j 0

/-- `P, A P, A² P, …, Aᵏ P`, each one's entries computed once from the previous one's. -/
def powArr {n : Nat} (A : Fin n → Fin n → Rat) : Nat → Array (Array Rat) →
    List (Array (Array Rat))
  | 0, P => [P]
  | k + 1, P => P :: powArr A k (arrOf n n fun i j => MatQ.sum fun l => A i l * atArr P l j)

/-- The bound on the rounding of each row of `x' = A x + B u` with `|x̂| ≤ X`, `|u| ≤ U`, as in
`recRow`, or `none`. -/
def rowDeltas (F : Fmt) (X U : Rat) : List (List Rat) → List (List Rat) → Option (List Rat)
  | [], [] => some []
  | ra :: A, rb :: B => (recRow F ra rb X 0 U).bind fun q =>
      (rowDeltas F X U A B).map (q.2 :: ·)
  | _, _ => none

/-- The checker's bound on the rounding error of `x_{t+1} = A x_t + B u_t` at every step, for
any inputs `|u| ≤ U`, given a bound `X` on every component of the computed state and a number of
steps `N` after which the loop contracts: `q = max_i Σⱼ |(A^N)ᵢⱼ| < 1`. With `δ` the bound on the
rounding of each row (from `X`), `V = max_i Σ_{p<N} Σⱼ |(Aᵖ)ᵢⱼ| δⱼ`,
`W = max_i Σ_{p<N} Σₖ |(Aᵖ B)ᵢₖ| U` and `X₀ = max_{p<N} max_i |(Aᵖ x₀)ᵢ|`, the error stays within
`V / (1 − q)` and the exact state within `X₀ + W / (1 − q)`; the bound is returned if that state
plus the error is within `X`. `none` otherwise. -/
def loopErrUp (F : Fmt) (A B : List (List Rat)) (x0 : List Rat) (U X : Rat) (N : Nat) :
    Option Rat :=
  let n := x0.length
  let m := (B.headD []).length
  if 0 ≤ F.u ∧ 0 ≤ F.eta ∧ 0 ≤ U ∧ 0 ≤ X ∧ 0 < N ∧ A.length = n ∧ B.length = n ∧
      A.all (·.length = n) = true ∧ B.all (·.length = m) = true then
    match rowDeltas F X U A B with
    | none => none
    | some ds =>
      let δ := vecOf n (ds.map qabs)
      let Am := atArr (n := n) (m := n) (arrOf n n (matOf n n A))
      let Bm := matOf n m B
      let ps := (powArr Am N (arrOf n n fun i j => if i = j then 1 else 0)).map
        (atArr (n := n) (m := n))
      let low := ps.take N
      let PN := ps.getD N fun _ _ => 0
      let q := maxFin n fun i => MatQ.sum fun j => qabs (PN i j)
      let V := maxFin n fun i => (low.map fun P => MatQ.sum fun j => qabs (P i j) * δ j).sum
      let W := maxFin n fun i =>
        (low.map fun P => MatQ.sum fun k => qabs (MatQ.mul P Bm i k) * U).sum
      let X0 := (low.map fun P => maxFin n fun i =>
        qabs (MatQ.mulVec P (vecOf n x0) i)).foldl max 0
      if q < 1 ∧ X0 + W / (1 - q) + V / (1 - q) ≤ X then some (V / (1 - q)) else none
  else none

end Float

end Englib

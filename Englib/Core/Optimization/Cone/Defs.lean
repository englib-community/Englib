/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Duality bounds of cone programs: definitions

The definitions of `Englib.Core.Optimization.Cone` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.ConeProgram

/-- One factor of the cone, taking the next coordinates. -/
inductive Cone where
  /-- `size` coordinates, each nonnegative. -/
  | nonneg (size : Nat)
  /-- A second-order cone of `size` coordinates: the first is at least the length of the rest. -/
  | soc (size : Nat)
  /-- A symmetric positive semidefinite matrix of `size × size` coordinates, row by row. -/
  | psd (size : Nat)

/-- The number of coordinates of the factor. -/
def Cone.dim : Cone → Nat
  | .nonneg k => k
  | .soc k => k
  | .psd d => d * d

/-- A factorisation `L diag(D) Lᵀ` that shows a matrix to be positive semidefinite. -/
structure Factor where
  /-- The factor `L`, row by row. -/
  L : Nat → Nat → Rat
  /-- The diagonal `D`. -/
  D : Nat → Rat

/-- `Σ_{k < d} L i k D k L j k`. -/
def Factor.entry (f : Factor) (d i j : Nat) : Rat :=
  ((List.range d).map fun k => f.L i k * f.D k * f.L j k).sum

/-- Is the block of `s` that starts at `o` in the cone? For a matrix block `f` shows it. -/
def Cone.holds (s : Nat → Rat) (o : Nat) (f : Factor) : Cone → Bool
  | .nonneg k => (List.range k).all fun j => decide (0 ≤ s (o + j))
  | .soc 0 => false
  | .soc (k + 1) =>
    decide (0 ≤ s o) &&
      decide (((List.range k).map fun j => s (o + 1 + j) * s (o + 1 + j)).sum ≤ s o * s o)
  | .psd d =>
    ((List.range d).all fun k => decide (0 ≤ f.D k)) &&
      (List.range d).all fun i => (List.range d).all fun j =>
        decide (s (o + i * d + j) = f.entry d i j)

/-- Is `s` in the product of the cones from coordinate `o` on? One factor is taken from `fs` for
each matrix block. -/
def holdsAll (s : Nat → Rat) : List Cone → Nat → List Factor → Bool
  | [], _, _ => true
  | c :: cs, o, fs =>
    let f := fs.headD ⟨fun _ _ => 0, fun _ => 0⟩
    c.holds s o f &&
      holdsAll s cs (o + c.dim) (match c with | .psd _ => fs.tail | _ => fs)

/-- The number of coordinates of a product of cones. -/
def dimAll (cs : List Cone) : Nat := (cs.map Cone.dim).sum

/-- A cone program: minimise `c · x` subject to `row_i · x = b_i` and `x` in the cones. -/
structure Program where
  /-- The factors of the cone, in order. -/
  cones : List Cone
  /-- The cost. -/
  c : Array Rat
  /-- The equations, each as terms `(coordinate, coefficient)` and a right-hand side. -/
  rows : List (List (Nat × Rat) × Rat)

/-- `row · x`. -/
def dot (x : Nat → Rat) (row : List (Nat × Rat)) : Rat := (row.map fun t => t.2 * x t.1).sum

/-- Takes `v` times a row away from `a`. -/
def takeAway (a : Array Rat) (v : Rat) : List (Nat × Rat) → Array Rat
  | [] => a
  | (j, q) :: rest => takeAway (a.modify j (· - v * q)) v rest

/-- `start − Σ_i y_i row_i`. -/
def slackFrom : Array Rat → List (List (Nat × Rat) × Rat) → List Rat → Array Rat
  | a, row :: rows, v :: ys => slackFrom (takeAway a v row.1) rows ys
  | a, _, _ => a

/-- `Σ_i y_i b_i`. -/
def objective : List (List (Nat × Rat) × Rat) → List Rat → Rat
  | row :: rows, v :: ys => v * row.2 + objective rows ys
  | _, _ => 0

/-- Every equation refers to coordinates that exist. -/
def Program.inRange (P : Program) : Bool :=
  P.c.size == dimAll P.cones && P.rows.all fun r => r.1.all fun t => decide (t.1 < P.c.size)

/-- A dual point `y` with `c − Aᵀy` in the cones shows that `b · y` is a lower bound. -/
def Program.lowerOk (P : Program) (y : List Rat) (fs : List Factor) (bound : Rat) : Bool :=
  let s := slackFrom P.c P.rows y
  holdsAll (fun j => s.getD j 0) P.cones 0 fs && decide (bound ≤ objective P.rows y)

/-- A dual ray `y` with `−Aᵀy` in the cones and `b · y > 0` shows that no point is feasible. -/
def Program.infeasibleOk (P : Program) (y : List Rat) (fs : List Factor) : Bool :=
  let s := slackFrom (Array.replicate P.c.size 0) P.rows y
  holdsAll (fun j => s.getD j 0) P.cones 0 fs && decide (0 < objective P.rows y)

/-- A primal point `x` that satisfies the equations, lies in the cones and costs at most
`bound`. -/
def Program.upperOk (P : Program) (x : Array Rat) (fs : List Factor) (bound : Rat) : Bool :=
  let v := fun j => x.getD j 0
  (P.rows.all fun r => decide (dot v r.1 = r.2)) && holdsAll v P.cones 0 fs &&
    decide (((List.range P.c.size).map fun j => P.c.getD j 0 * v j).sum ≤ bound)

end Englib.ConeProgram

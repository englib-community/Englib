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

/-- The entry `(i, j)` of a matrix of integers (0 outside it). -/
def entry (M : Array (Array Int)) (i j : Nat) : Int := (M.getD i #[]).getD j 0

/-- The `d × d` matrix with the entries `f i j`. -/
def table (d : Nat) (f : Nat → Nat → Int) : Array (Array Int) :=
  Array.ofFn (n := d) fun i => Array.ofFn (n := d) fun j => f i.val j.val

/-- Is the symmetric `d × d` integer matrix positive semidefinite? One step of fraction-free
(Bareiss) elimination: a negative pivot refutes it; a zero pivot needs a zero row; a positive one
leaves `(p · M − column · row) / prev`, whose division is exact (and is checked to be). `prev` is
the last positive pivot. -/
def bareiss : Nat → Int → Array (Array Int) → Bool
  | 0, _, _ => true
  | d + 1, prev, M =>
    let p := entry M 0 0
    if p < 0 then false
    else if p = 0 then
      ((List.range d).all fun j => decide (entry M 0 (j + 1) = 0)) &&
        bareiss d prev (table d fun i j => entry M (i + 1) (j + 1))
    else
      let raw := fun i j => p * entry M (i + 1) (j + 1) - entry M (i + 1) 0 * entry M 0 (j + 1)
      let next := table d fun i j => raw i j / prev
      ((List.range d).all fun i => (List.range d).all fun j =>
          decide (entry next i j * prev = raw i j)) &&
        bareiss d p next

/-- A common denominator of the block. -/
def blockDen (s : Nat → Rat) (o d : Nat) : Nat :=
  (List.range (d * d)).foldl (fun a t => a.lcm (s (o + t)).den) 1

/-- Is the `d × d` block of `s` at `o` a symmetric positive semidefinite matrix? It is scaled to
integers and eliminated. -/
def psdBlock (s : Nat → Rat) (o d : Nat) : Bool :=
  let den := blockDen s o d
  let M := table d fun i j => (s (o + i * d + j) * den).num
  decide (0 < den) &&
    ((List.range d).all fun i => (List.range d).all fun j =>
      decide ((entry M i j : Rat) = s (o + i * d + j) * den) &&
        decide (entry M i j = entry M j i)) &&
    bareiss d 1 M

/-- Is the block of `s` that starts at `o` in the cone? -/
def Cone.holds (s : Nat → Rat) (o : Nat) : Cone → Bool
  | .nonneg k => (List.range k).all fun j => decide (0 ≤ s (o + j))
  | .soc 0 => false
  | .soc (k + 1) =>
    decide (0 ≤ s o) &&
      decide (((List.range k).map fun j => s (o + 1 + j) * s (o + 1 + j)).sum ≤ s o * s o)
  | .psd d => psdBlock s o d

/-- Is `s` in the product of the cones from coordinate `o` on? -/
def holdsAll (s : Nat → Rat) : List Cone → Nat → Bool
  | [], _ => true
  | c :: cs, o => c.holds s o && holdsAll s cs (o + c.dim)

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
def Program.lowerOk (P : Program) (y : List Rat) (bound : Rat) : Bool :=
  let s := slackFrom P.c P.rows y
  holdsAll (fun j => s.getD j 0) P.cones 0 && decide (bound ≤ objective P.rows y)

/-- A dual ray `y` with `−Aᵀy` in the cones and `b · y > 0` shows that no point is feasible. -/
def Program.infeasibleOk (P : Program) (y : List Rat) : Bool :=
  let s := slackFrom (Array.replicate P.c.size 0) P.rows y
  holdsAll (fun j => s.getD j 0) P.cones 0 && decide (0 < objective P.rows y)

/-- A primal point `x` that satisfies the equations, lies in the cones and costs at most
`bound`. -/
def Program.upperOk (P : Program) (x : Array Rat) (bound : Rat) : Bool :=
  let v := fun j => x.getD j 0
  (P.rows.all fun r => decide (dot v r.1 = r.2)) && holdsAll v P.cones 0 &&
    decide (((List.range P.c.size).map fun j => P.c.getD j 0 * v j).sum ≤ bound)

end Englib.ConeProgram

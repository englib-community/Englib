/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Proofs of mixed-integer linear programs: definitions

The definitions of `Englib.Core.Optimization.Vipr` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.Vipr

/-- A linear form as terms `(variable, coefficient)`. -/
abbrev Terms := List (Nat × Rat)

/-- A linear constraint: `terms` (sense) `rhs`, the sense being `-1` for `≤`, `0` for `=` and
`1` for `≥`. -/
structure Row where
  /-- The left-hand side, sorted by variable, without zeros. -/
  terms : Terms
  /-- `-1`, `0` or `1`. -/
  sense : Int
  /-- The right-hand side. -/
  rhs : Rat
  deriving Inhabited

/-- Adds up the terms of one variable that stand next to each other, and drops zeros. -/
def collapse : Terms → Terms
  | [] => []
  | (i, a) :: l =>
    match collapse l with
    | (j, b) :: r =>
      if i = j then (if a + b = 0 then r else (i, a + b) :: r)
      else if a = 0 then (j, b) :: r else (i, a) :: (j, b) :: r
    | [] => if a = 0 then [] else [(i, a)]

/-- The terms sorted by variable, one per variable, without zeros. -/
def norm (l : Terms) : Terms := collapse (l.mergeSort fun p q => p.1 ≤ q.1)

/-- A constraint that no point satisfies because its left-hand side is empty: `0 ≥ 1`. -/
def Row.absurd (d : Row) : Bool :=
  d.terms.isEmpty &&
    ((decide (d.sense ≤ 0) && decide (d.rhs < 0)) || (decide (0 ≤ d.sense) && decide (0 < d.rhs)))

/-- `d` dominates `c`: whatever satisfies `d` satisfies `c`, seen from the two constraints alone. -/
def Row.dominates (d c : Row) : Bool :=
  d.absurd ||
    (decide (d.terms = c.terms) &&
      ((decide (0 < c.sense) && decide (0 ≤ d.sense) && decide (c.rhs ≤ d.rhs)) ||
       (decide (c.sense < 0) && decide (d.sense ≤ 0) && decide (d.rhs ≤ c.rhs)) ||
       (decide (c.sense = 0) && decide (d.sense = 0) && decide (d.rhs = c.rhs))))

/-- Every coefficient is a whole number and stands before an integer variable. -/
def integral (isInt : Nat → Bool) (l : Terms) : Bool :=
  l.all fun p => decide (p.2.den = 1) && isInt p.1

/-- Why a derived constraint holds. -/
inductive Reason where
  /-- It is assumed (a branch of the search). -/
  | asm
  /-- It follows from a combination of earlier constraints, given as `(index, multiplier)`. -/
  | lin (parts : List (Nat × Rat))
  /-- The same, followed by rounding the right-hand side. -/
  | rnd (parts : List (Nat × Rat))
  /-- It holds on both sides of a branch: constraint `i₁` under the assumption `l₁`, and `i₂`
  under `l₂`. -/
  | uns (i₁ l₁ i₂ l₂ : Nat)
  /-- It cuts off the points that are no better than a solution that is given. -/
  | sol

/-- A derived constraint with its reason. -/
structure Deriv where
  /-- The constraint. -/
  row : Row
  /-- Why it holds. -/
  reason : Reason

/-- A constraint that has been shown, with the assumptions it rests on. -/
structure Done where
  /-- The constraint. -/
  row : Row
  /-- The indices of the assumptions, increasing. -/
  asm : List Nat
  deriving Inhabited

/-- The union of two increasing lists, by merging them: one pass over both. -/
def union : List Nat → List Nat → List Nat
  | [], m => m
  | l, [] => l
  | a :: l, b :: m =>
    if a < b then a :: union l (b :: m)
    else if b < a then b :: union (a :: l) m
    else a :: union l m

/-- A combination of constraints as it is being added up. -/
structure Sum where
  /-- The left-hand side, not yet sorted. -/
  terms : Terms
  /-- The right-hand side. -/
  rhs : Rat
  /-- The assumptions used so far. -/
  asm : List Nat
  /-- Some multiplier pushes towards `≥`. -/
  up : Bool
  /-- Some multiplier pushes towards `≤`. -/
  down : Bool

/-- Adds up `λ C` over the `(index of C, λ)` given. -/
def gather (done : Array Done) : List (Nat × Rat) → Except String Sum
  | [] => .ok ⟨[], 0, [], false, false⟩
  | (i, l) :: parts =>
    match done[i]?, gather done parts with
    | none, _ => .error s!"constraint {i} is not yet shown"
    | _, .error e => .error e
    | some d, .ok s =>
      .ok ⟨(d.row.terms.map fun p => (p.1, l * p.2)) ++ s.terms, l * d.row.rhs + s.rhs,
        union d.asm s.asm, s.up || decide (0 < l * d.row.sense),
        s.down || decide (l * d.row.sense < 0)⟩

/-- The combination `Σ λ C` of earlier constraints, with the union of their assumptions. It is
refused unless every multiplier pushes the same way. -/
def combine (done : Array Done) (parts : List (Nat × Rat)) : Except String Done :=
  match gather done parts with
  | .error e => .error e
  | .ok s =>
    if s.up && s.down then
      .error "the multipliers push in both directions: not a valid combination"
    else .ok ⟨⟨norm s.terms, if s.up then 1 else if s.down then -1 else 0, s.rhs⟩, s.asm⟩

/-- The rounded constraint: only for an inequality in integer variables with whole
coefficients. -/
def round (isInt : Nat → Bool) (d : Row) : Except String Row :=
  if !integral isInt d.terms then
    .error "rounding needs whole coefficients on integer variables"
  else if 0 < d.sense then .ok { d with rhs := (d.rhs.ceil : Rat) }
  else if d.sense < 0 then .ok { d with rhs := (d.rhs.floor : Rat) }
  else .error "an equation cannot be rounded"

/-- The two constraints of a branch: the same terms, integral, `≤ β` and `≥ β + 1` with `β`
whole, in either order. -/
def splits (isInt : Nat → Bool) (a b : Row) : Bool :=
  decide (a.terms = b.terms) && integral isInt a.terms &&
    ((decide (a.sense < 0) && decide (0 < b.sense) && decide (a.rhs.den = 1) &&
        decide (b.rhs = a.rhs + 1)) ||
     (decide (b.sense < 0) && decide (0 < a.sense) && decide (b.rhs.den = 1) &&
        decide (a.rhs = b.rhs + 1)))

/-- One step: the derived constraint with its assumptions, if its reason checks. `cut` is the
constraint that `sol` may use, if there is a solution. -/
def step (isInt : Nat → Bool) (cut : Option Row) (done : Array Done) (d : Deriv) :
    Except String Done :=
  match d.reason with
  | .asm => .ok ⟨d.row, [done.size]⟩
  | .lin parts =>
    match combine done parts with
    | .error e => .error e
    | .ok c =>
      if c.row.dominates d.row then .ok ⟨d.row, c.asm⟩
      else .error "the combination does not give the constraint"
  | .rnd parts =>
    match combine done parts with
    | .error e => .error e
    | .ok c =>
      match round isInt c.row with
      | .error e => .error e
      | .ok r =>
        if r.dominates d.row then .ok ⟨d.row, c.asm⟩
        else .error "the rounded combination does not give the constraint"
  | .uns i₁ l₁ i₂ l₂ =>
    match done[i₁]?, done[i₂]?, done[l₁]?, done[l₂]? with
    | some a, some b, some p, some q =>
      if !(a.row.dominates d.row && b.row.dominates d.row) then
        .error "one of the two branches does not give the constraint"
      else if !splits isInt p.row q.row then
        .error "the two assumptions are not the two sides of a branch on a whole number"
      else .ok ⟨d.row, union (a.asm.filter (· ≠ l₁)) (b.asm.filter (· ≠ l₂))⟩
    | _, _, _, _ => .error "uns refers to a constraint that is not yet shown"
  | .sol =>
    match cut with
    | none => .error "sol needs a solution and a minimum or maximum to bound"
    | some c =>
      if c.dominates d.row then .ok ⟨d.row, []⟩
      else .error "no given solution is good enough for this bound"

/-- All the steps in turn, starting from the constraints of the problem. -/
def run (isInt : Nat → Bool) (cut : Option Row) :
    List Deriv → Array Done → Except String (Array Done)
  | [], done => pure done
  | d :: rest, done =>
    match step isInt cut done d with
    | .ok c => run isInt cut rest (done.push c)
    | .error e => throw s!"derivation of constraint {done.size}: {e}"

/-- A mixed-integer linear program. -/
structure Problem where
  /-- Which variables must be whole numbers. -/
  isInt : Nat → Bool
  /-- Minimise (`true`) or maximise. -/
  isMin : Bool
  /-- The objective. -/
  obj : Terms
  /-- The constraints, bounds included. -/
  cons : List Row

/-- What is claimed about a program. -/
inductive Claim where
  /-- No point satisfies the constraints. -/
  | infeasible
  /-- Bounds of the optimum; `none` for no claim on that side. -/
  | range (lower upper : Option Rat)

/-- The value of `t` at the point `pt`. -/
def value (pt : Array Rat) (t : Terms) : Rat := (t.map fun p => p.2 * pt.getD p.1 0).sum

/-- Does the point satisfy the constraint? -/
def satAt (pt : Array Rat) (c : Row) : Bool :=
  if c.sense < 0 then decide (value pt c.terms ≤ c.rhs)
  else if c.sense = 0 then decide (value pt c.terms = c.rhs)
  else decide (c.rhs ≤ value pt c.terms)

/-- Does the point satisfy every constraint, with whole numbers where they are required? -/
def Problem.feasibleAt (P : Problem) (pt : Array Rat) : Bool :=
  P.cons.all (satAt pt) &&
    (List.range pt.size).all fun i => !P.isInt i || decide ((pt.getD i 0).den = 1)

/-- The objective value of the best of the points. -/
def Problem.best (P : Problem) : List (Array Rat) → Option Rat
  | [] => none
  | pt :: rest =>
    let v := value pt P.obj
    match P.best rest with
    | none => some v
    | some w => some (if P.isMin then min v w else max v w)

/-- The constraint that `sol` may use: no worse than the best point, and strictly better when the
objective takes only whole values. -/
def Problem.cut (P : Problem) (best : Rat) : Row :=
  let shift : Rat := if integral P.isInt P.obj then 1 else 0
  ⟨P.obj, if P.isMin then -1 else 1, if P.isMin then best - shift else best + shift⟩

/-- The bound that the derivations have to show: the lower one when minimising, the upper one
when maximising. -/
def Problem.proven (P : Problem) (lower upper : Option Rat) : Option Rat :=
  if P.isMin then lower else upper

/-- The bound that a given point has to show. -/
def Problem.attained (P : Problem) (lower upper : Option Rat) : Option Rat :=
  if P.isMin then upper else lower

/-- For a claim of infeasibility: no solution is given, and the last constraint is a
contradiction that rests on no assumption. -/
def showsNone (sols : List (Array Rat)) (last : Option Done) : Except String Unit :=
  if !sols.isEmpty then .error "claimed infeasible, and a solution is given"
  else match last with
    | none => .error "there is nothing that shows infeasibility"
    | some d =>
      if d.asm.isEmpty && d.row.absurd then .ok ()
      else .error "the last constraint is not a contradiction free of assumptions"

/-- For a bound that the derivations have to show: the last constraint gives it, free of
assumptions, and no given solution is better. -/
def Problem.showsBound (P : Problem) (best : Option Rat) (last : Option Done) :
    Option Rat → Except String Unit
  | none => .ok ()
  | some b =>
    match last with
    | none => .error "there is nothing that shows the bound"
    | some d =>
      if !(d.asm.isEmpty && d.row.dominates ⟨P.obj, if P.isMin then 1 else -1, b⟩) then
        .error "the last constraint does not give the claimed bound free of assumptions"
      else match best with
        | none => .ok ()
        | some w =>
          if (if P.isMin then decide (b ≤ w) else decide (w ≤ b)) then .ok ()
          else .error "a given solution is better than the claimed bound"

/-- For a bound that a solution has to show. -/
def Problem.showsPoint (P : Problem) (best : Option Rat) : Option Rat → Except String Unit
  | none => .ok ()
  | some a =>
    match best with
    | none => .error "a bound that a solution must show needs a solution"
    | some w =>
      if (if P.isMin then decide (w ≤ a) else decide (a ≤ w)) then .ok ()
      else .error s!"no given solution is as good as {a}: the best has value {w}"

/-- The whole check: the points are feasible, every derivation holds, and the last one says what
is claimed, resting on no assumption. -/
def Problem.check (P : Problem) (claim : Claim) (sols : List (Array Rat))
    (derivs : List Deriv) : Except String Unit :=
  if !sols.all P.feasibleAt then .error "a given solution is not feasible"
  else
    match run P.isInt ((P.best sols).map P.cut) derivs
        (P.cons.map fun c => (⟨c, []⟩ : Done)).toArray with
    | .error e => .error e
    | .ok proven =>
      match claim with
      | .infeasible => showsNone sols proven.back?
      | .range lower upper =>
        match P.showsBound (P.best sols) proven.back? (P.proven lower upper) with
        | .error e => .error e
        | .ok () => P.showsPoint (P.best sols) (P.attained lower upper)

end Englib.Vipr

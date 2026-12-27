/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Experiment.Defs
public import Englib.Core.Poly.Multi.Defs

/-!
# How far a plan is from the best: definitions

The definitions of `Englib.Core.Experiment.Optimal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Optimal

open Experiment MatQ

/-! ### A polynomial is not negative on a box -/

/-- The coefficients of `l` times `a u + b t`, when `l` holds those of `Σ_j l_j t^j u^(n-j)`. -/
def step (a b : Rat) (l : List Rat) : List Rat :=
  (l.map (a * ·) ++ [0]).zipWith (· + ·) (0 :: l.map (b * ·))

/-- `f` applied `n` times. -/
def times {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (times f n x)

/-- The coefficients `s_j` with `x^e = Σ_j s_j t^j u^(n-j)` for `x = a u + b t`, `u + t = 1` and
`e ≤ n` (the Bernstein coefficients of `x^e` on `[a, b]`, times a binomial number). -/
def powRow (n : Nat) (a b : Rat) (e : Nat) : List Rat :=
  times (step 1 1) (n - e) (times (step a b) e [1])

/-- Add a term to a polynomial whose terms have different exponents. -/
def addTerm (t : Rat × List Nat) : MvPoly → MvPoly
  | [] => [t]
  | s :: p => if s.2 = t.2 then (s.1 + t.1, s.2) :: p else s :: addTerm t p

/-- The same polynomial with one term for each list of exponents. -/
def collect (p : MvPoly) : MvPoly := p.foldl (fun q t => if t.1 = 0 then q else addTerm t q) []

/-- The greatest exponent of the first variable. -/
def headDeg (p : MvPoly) : Nat := p.foldl (fun n t => max n (t.2.headD 0)) 0

/-- **A sufficient test for `p ≥ 0` on a box** (the interval of each variable): written in the
powers of `t` and `u = 1 - t`, the distances to the two ends of each interval, `p` has no negative
coefficient. -/
def nonnegOn : List (Rat × Rat) → MvPoly → Bool
  | [], p => p.all (fun t => t.2.all (· == 0)) && decide (0 ≤ (p.map (·.1)).sum)
  | (a, b) :: r, p =>
    let n := headDeg p
    let rows := (List.range (n + 1)).toArray.map (powRow n a b)
    (List.range (n + 1)).all fun j => nonnegOn r <| collect <| p.map fun t =>
      (t.1 * (rows.getD (t.2.headD 0) []).getD j 0, t.2.tail)

/-- A box cut into cells: `cut j v p q` cuts at the value `v` of the variable `j`, with `p` for the
part below and `q` for the part above. -/
inductive Cells where
  /-- One cell. -/
  | leaf
  /-- A cut in two. -/
  | cut (j : Nat) (v : Rat) (p q : Cells)
  deriving Inhabited

/-- `nonnegOn` in every cell. -/
def Cells.ok (p : MvPoly) : Cells → List (Rat × Rat) → Bool
  | .leaf, B => nonnegOn B p
  | .cut j v l r, B =>
    let c := B.getD j (0, 0)
    l.ok p (B.set j (c.1, v)) && r.ok p (B.set j (v, c.2))

/-! ### Squares -/

/-- For each of `k` variables, whether it appears in `p` with even powers only. -/
def evenVars (k : Nat) (p : MvPoly) : List Bool :=
  (List.range k).map fun j => p.all fun t => t.2.getD j 0 % 2 == 0

/-- The exponents after `x² ` is taken as the variable where the flag is set. -/
def halve : List Bool → List Nat → List Nat
  | _, [] => []
  | [], e => e
  | s :: S, k :: e => (if s then k / 2 else k) :: halve S e

/-- The interval of `x²` for `x` in `[a, b]`. -/
def sqRange (c : Rat × Rat) : Rat × Rat :=
  if 0 ≤ c.1 then (c.1 * c.1, c.2 * c.2)
  else if c.2 ≤ 0 then (c.2 * c.2, c.1 * c.1) else (0, max (c.1 * c.1) (c.2 * c.2))

/-- The box after `x²` is taken as the variable where the flag is set. -/
def sqBox (S : List Bool) (B : List (Rat × Rat)) : List (Rat × Rat) :=
  B.zipWith (fun c s => if s then sqRange c else c) S

/-! ### The plan -/

/-- Where the tests may be made. -/
inductive Domain where
  /-- At one of these points. -/
  | points (l : List (List Rat))
  /-- Anywhere in this box, cut into cells for the proof. -/
  | box (B : List (Rat × Rat)) (c : Cells)
  deriving Inhabited

/-- A plan and the claim on it. -/
structure Problem where
  /-- The number of factors. -/
  k : Nat
  /-- The terms of the model, each with `k` exponents. -/
  model : Array Term
  /-- The levels of the tests. -/
  tests : Array (List Rat)
  /-- The share of the tests made at each. -/
  weights : Array Rat
  /-- The inverse of the information matrix (evidence). -/
  inv : Array (Array Rat)
  /-- The claimed efficiency. -/
  eff : Rat
  /-- Where the tests may be made. -/
  domain : Domain
  deriving Inhabited

namespace Problem

variable (P : Problem)

/-- The entry `(a, b)` of the information matrix of one test on average,
`Σ_i w_i f_a(x_i) f_b(x_i)`, from the table `X` of the terms at the tests. -/
def info (X : Array (Array Rat)) (a b : Fin P.model.size) : Rat :=
  MatQ.sum fun i : Fin P.tests.size => P.weights.getD i 0 * (entryQ X i a * entryQ X i b)

/-- The whole information matrix, each entry computed once. -/
def infoTable (X : Array (Array Rat)) : Array (Array Rat) :=
  (Array.finRange P.model.size).map fun a => (Array.finRange P.model.size).map (P.info X a)

/-- The inverse as a function. -/
def G (a b : Fin P.model.size) : Rat := entryQ P.inv a b

/-- `f(x)ᵀ M⁻¹ f(x)` at the point `x`: the variance of the fitted value there, as a multiple of the
variance of one test divided by the number of tests. -/
def spread (x : List Rat) : Rat :=
  let f := P.model.map fun t => t.val x
  MatQ.quad P.G fun a => f.getD a 0

/-- The polynomial `p - e f(x)ᵀ M⁻¹ f(x)`, for `p` terms and the efficiency `e`. -/
def gap : MvPoly :=
  collect ((P.model.size, List.replicate P.k 0) :: MvPoly.smul (-P.eff)
    (MvPoly.gramQ (fun a : Fin P.model.size => P.model.getD a []) P.G))

/-- The claim on the domain: `e f(x)ᵀ M⁻¹ f(x) ≤ p` at every point, and the tests are in it. -/
def domainOk : Bool :=
  match P.domain with
  | .points l => (l.all fun x => decide (P.eff * P.spread x ≤ P.model.size)) &&
      P.tests.all fun x => l.contains x
  | .box B c =>
    let q := P.gap
    let S := evenVars P.k q
    decide (B.length = P.k) && (B.all fun c => decide (c.1 ≤ c.2)) &&
      c.ok (q.map fun t => (t.1, halve S t.2)) (sqBox S B) &&
      P.tests.all fun x => (List.range P.k).all fun j =>
        let c := B.getD j (0, 0)
        decide (c.1 ≤ x.getD j 0) && decide (x.getD j 0 ≤ c.2)

/-- **The check.** -/
def check : Bool :=
  let X := table P.tests P.model
  let M := P.infoTable X
  decide (0 < P.model.size) && decide (0 < P.eff) &&
    (P.weights.all fun w => decide (0 ≤ w)) &&
    decide (MatQ.sum (fun i : Fin P.tests.size => P.weights.getD i 0) = 1) &&
    ((List.finRange P.model.size).all fun a => (List.finRange P.model.size).all fun b =>
      decide (MatQ.dot (P.G a) (fun c => entryQ M c b) = if a = b then 1 else 0)) &&
    P.domainOk

end Problem

end Optimal

end Englib

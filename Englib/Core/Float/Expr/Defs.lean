/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Cholesky.Defs

/-!
# Rounding in formulas: definitions

The definitions of `Englib.Core.Float.Expr` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Float

/-- `x` is a finite number of the binary format `B` (`x / 2^q` an integer for `q = quantum x`,
and `|x|` at most the largest finite number), so that rounding it in any direction gives `x`;
with `flush`, also `0` or normal (at least the least positive normal number in magnitude), so
that flushing to zero keeps it. -/
def Binary.isExact (B : Binary) (flush : Bool) (x : Rat) : Bool :=
  (x / pow2 (B.quantum x)).den == 1 && decide (qabs x ≤ B.maxFinite) &&
    (!flush || x == 0 || decide (B.minNormal ≤ qabs x))

/-- An operation of a formula. -/
inductive EOp where
  /-- `x + y`. -/
  | add
  /-- `x − y`. -/
  | sub
  /-- `x · y`. -/
  | mul
  /-- `x / y`. -/
  | div
  /-- `x · y + z`, rounded once (a fused multiply-add). -/
  | fma
  /-- `√x`. -/
  | sqrt
  /-- `−x` (exact). -/
  | neg
  deriving Repr, Inhabited, DecidableEq

/-- The number of operands of an operation. -/
def EOp.arity : EOp → Nat
  | .add | .sub | .mul | .div => 2
  | .fma => 3
  | .sqrt | .neg => 1

/-- The operation of a name: `"add"`, `"sub"`, `"mul"`, `"div"`, `"fma"`, `"sqrt"`, `"neg"`. -/
def EOp.ofName : String → Option EOp
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | "fma" => some .fma
  | "sqrt" => some .sqrt
  | "neg" => some .neg
  | _ => none

/-- A step of a formula: an operation on the values at the places `args` (the inputs first,
then the results of the earlier steps, in order). -/
structure ENode where
  /-- The operation. -/
  op : EOp
  /-- The places of its operands. -/
  args : List Nat
  deriving Repr, Inhabited

/-- The exact result of an operation on fractions, the square root apart (then `0`). -/
def EOp.evalQ : EOp → List Rat → Rat
  | .add, v => v.getD 0 0 + v.getD 1 0
  | .sub, v => v.getD 0 0 - v.getD 1 0
  | .mul, v => v.getD 0 0 * v.getD 1 0
  | .div, v => v.getD 0 0 / v.getD 1 0
  | .fma, v => v.getD 0 0 * v.getD 1 0 + v.getD 2 0
  | .sqrt, _ => 0
  | .neg, v => -v.getD 0 0

/-- The reference value of an operation on reference values: its exact result, or for the
square root a fraction near it (`sqrtNear`). -/
def EOp.center (op : EOp) (c : List Rat) : Rat :=
  match op with
  | .sqrt => (sqrtNear (c.getD 0 0)).1
  | _ => op.evalQ c

/-- A bound on the distance from the result of the operation on any operands within `ρ` of the
reference values `c` to the reference value of the result (`EOp.center`), or `none` (a divisor
or a square root too near zero). -/
def EOp.rad (op : EOp) (c ρ : List Rat) : Option Rat :=
  let c0 := c.getD 0 0
  let c1 := c.getD 1 0
  let r0 := ρ.getD 0 0
  let r1 := ρ.getD 1 0
  match op with
  | .add | .sub => some (r0 + r1)
  | .mul => some (qabs c0 * r1 + qabs c1 * r0 + r0 * r1)
  | .fma => some (qabs c0 * r1 + qabs c1 * r0 + r0 * r1 + ρ.getD 2 0)
  | .neg => some r0
  | .div =>
    if 0 < qabs c1 - r1 then some ((r0 * qabs c1 + qabs c0 * r1) / ((qabs c1 - r1) * qabs c1))
    else none
  | .sqrt =>
    let z := (sqrtNear c0).1
    let δ := (sqrtNear c0).2
    let z' := (sqrtNear (c0 - r0)).1
    if 0 < z ∧ 0 ≤ δ ∧ z * z ≤ c0 ∧ c0 ≤ (z + δ) * (z + δ) ∧ 0 ≤ c0 - r0 ∧ 0 ≤ z' ∧
        z' * z' ≤ c0 - r0 then some (r0 / (z + z') + δ)
    else none

/-- One step of a formula on a store of `(reference value c, computed error a, exact error r)`:
the computed value is within `a` of `c`, the exact one within `r`. The computed result is exact
when its operands are (`a = 0`) and their exact result `c` is a number of the format (`ex c`,
`Binary.isExact`); otherwise it is rounded with the model `F`. The negation is exact; the square
root is rounded (`RoundsSqrt`). The reference value is then shortened (`upQ`), both errors
growing by the difference. `none` if a divisor or a square root may be near zero, or a result
may overflow. -/
def eStep (F : Fmt) (ex : Rat → Bool) (st : Array (Rat × Rat × Rat)) (n : ENode) :
    Option (Rat × Rat × Rat) :=
  let g := fun i => st.getD i (0, 0, 0)
  let cs := n.args.map fun i => (g i).1
  let as := n.args.map fun i => (g i).2.1
  let rs := n.args.map fun i => (g i).2.2
  let c := n.op.center cs
  match n.op.rad cs as, n.op.rad cs rs with
  | some G, some R =>
    let a? : Option Rat :=
      if n.op = .neg then some G
      else if n.op ≠ .sqrt ∧ as.all (· == 0) ∧ ex c then some 0
      else if qabs c + G ≤ F.max then some (G + F.u * (qabs c + G) + F.eta)
      else none
    a?.map fun a =>
      if a = 0 then (c, 0, upQ R)
      else
        let c' := upQ c
        (c', upQ (a + (c' - c)), upQ (R + (c' - c)))
  | _, _ => none

/-- The steps of a formula in turn, each result pushed on the store. -/
def eRun (F : Fmt) (ex : Rat → Bool) :
    Array (Rat × Rat × Rat) → List ENode → Option (Array (Rat × Rat × Rat))
  | st, [] => some st
  | st, n :: rest => (eStep F ex st n).bind fun q => eRun F ex (st.push q) rest

/-- For a formula on the inputs `xs` (each exact): a bound on the distance from its computed
result (the last step's) to its exact result, or `none` (no step, a condition fails, or `F` has
a negative error). -/
def exprErrUp (F : Fmt) (ex : Rat → Bool) (xs : List Rat) (prog : List ENode) : Option Rat :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta ∧ prog ≠ [] then
    (eRun F ex (xs.map fun x => (x, 0, 0)).toArray prog).map fun st =>
      let q := st.getD (st.size - 1) (0, 0, 0)
      upQ (q.2.1 + q.2.2)
  else none

end Float

end Englib

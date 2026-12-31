/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Variety reduction: definitions

The definitions of `Englib.Core.VarietyReduction` that the checker runs (see there for what
they mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace VarietyReduction

/-- How the value of a part type must compare with what a use needs. -/
inductive Relation where
  /-- The type's value is at least the need (a strength, an area, a length). -/
  | atLeast
  /-- The type's value is at most the need (a length that must fit, a weight). -/
  | atMost
  /-- The type's value is exactly the need (a thread, a hole, a connection size). -/
  | equal
  deriving DecidableEq, Repr, Inhabited

/-- `value` meets `need` under the relation. -/
def Relation.Holds : Relation → Rat → Rat → Prop
  | .atLeast, value, need => need ≤ value
  | .atMost, value, need => value ≤ need
  | .equal, value, need => value = need

instance (r : Relation) (value need : Rat) : Decidable (r.Holds value need) := by
  cases r <;> unfold Relation.Holds <;> infer_instance

/-- A variety reduction problem: `d` uses (demands) of parts, `T` candidate part types and `r`
rules. Use `i` needs `qty i` parts, and the value `need i k` for rule `k`; type `t` has the
value `value t k` for rule `k`, costs `unit t` per part and `fixed t` for being kept at all
(stocking, ordering, handling: an estimate given by the user). -/
structure Problem (d T r : Nat) where
  /-- Number of parts each use needs. -/
  qty : Fin d → Rat
  /-- What each use needs, rule by rule. -/
  need : Fin d → Fin r → Rat
  /-- The relation of each rule. -/
  rel : Fin r → Relation
  /-- The value of each type for each rule. -/
  value : Fin T → Fin r → Rat
  /-- Cost of one part of each type. -/
  unit : Fin T → Rat
  /-- Cost of keeping each type. -/
  fixed : Fin T → Rat

variable {d T r : Nat}

/-- Sum of a finite family of rationals (the model's `∑`, `sumQ_eq`). -/
def sumQ {n : Nat} (f : Fin n → Rat) : Rat := (List.ofFn f).sum

/-- Number of types kept. -/
def count {T : Nat} (chosen : Fin T → Bool) : Nat :=
  (List.ofFn fun t => if chosen t then 1 else 0).sum

namespace Problem

variable (P : Problem d T r)


/-- Type `t` may serve use `i`: it meets every rule. -/
def Allowed (i : Fin d) (t : Fin T) : Prop := ∀ k, (P.rel k).Holds (P.value t k) (P.need i k)

instance (i : Fin d) (t : Fin T) : Decidable (P.Allowed i t) := by
  unfold Allowed; infer_instance

/-- Cost of a choice: the parts, plus the cost of every type kept. -/
def cost (chosen : Fin T → Bool) (assign : Fin d → Fin T) : Rat :=
  sumQ (fun i => P.qty i * P.unit (assign i)) +
    sumQ (fun t => if chosen t then P.fixed t else 0)

/-- A choice of at most `K` types, and an assignment of every use to a kept type that may
serve it. -/
def Feasible (K : Nat) (chosen : Fin T → Bool) (assign : Fin d → Fin T) : Prop :=
  (∀ i, chosen (assign i) = true ∧ P.Allowed i (assign i)) ∧ count chosen ≤ K

instance (K : Nat) (chosen : Fin T → Bool) (assign : Fin d → Fin T) :
    Decidable (P.Feasible K chosen assign) := by
  unfold Feasible; infer_instance

/-- What use `i` would pay above `unit t` for type `t`, at the price `v i`: `max 0 (v i - qty i
unit t)` if `t` may serve `i`, else `0`. -/
def excess (v : Fin d → Rat) (i : Fin d) (t : Fin T) : Rat :=
  if P.Allowed i t then max 0 (v i - P.qty i * P.unit t) else 0

/-- Prices of the uses `v` and a price `λ ≥ 0` of a type, such that no type collects from the
uses it may serve more than its cost of being kept plus `λ`: a feasible solution of the dual of
the linear relaxation. -/
def DualOK (v : Fin d → Rat) (lam : Rat) : Prop :=
  0 ≤ lam ∧ ∀ t, sumQ (fun i => P.excess v i t) ≤ P.fixed t + lam

instance (v : Fin d → Rat) (lam : Rat) : Decidable (P.DualOK v lam) := by
  unfold DualOK; infer_instance

/-- The lower bound given by the prices: `∑ v - K λ`. -/
def lower (K : Nat) (v : Fin d → Rat) (lam : Rat) : Rat := sumQ v - K * lam

/-- `light i` is a cheapest type per part that may serve use `i`. -/
def LightestQ (light : Fin d → Fin T) : Prop :=
  ∀ i, P.Allowed i (light i) ∧ ∀ t, P.Allowed i t → P.unit (light i) ≤ P.unit t

instance (light : Fin d → Fin T) : Decidable (P.LightestQ light) := by
  unfold LightestQ; infer_instance

/-- Cost of the parts of an assignment, without the cost of keeping types. -/
def partsCost (assign : Fin d → Fin T) : Rat := sumQ fun i => P.qty i * P.unit (assign i)

/-- The tolerances on extra cost, against the parts cost `base` of the lightest design `light`:
quantities not negative; the extra cost of every use over its lightest type at most `perUse`
times `base`; and the extra cost of all uses at most `total` times `base`. -/
def TolAtQ (base : Rat) (light assign : Fin d → Fin T) (perUse total : Rat) : Prop :=
  (∀ i, 0 ≤ P.qty i) ∧
    (∀ i, P.qty i * P.unit (assign i) - P.qty i * P.unit (light i) ≤ perUse * base) ∧
    P.partsCost assign - base ≤ total * base

instance (base : Rat) (light assign : Fin d → Fin T) (perUse total : Rat) :
    Decidable (P.TolAtQ base light assign perUse total) := by
  unfold TolAtQ; infer_instance

/-- **The tolerances on extra cost** of an assignment over the lightest design `light`: each
use at most `perUse`, all uses together at most `total`, as shares of the lightest design's parts
cost (rare uses may take a clearly stronger type, but never cost much in all). -/
def WithinTolQ (light assign : Fin d → Fin T) (perUse total : Rat) : Prop :=
  P.TolAtQ (P.partsCost light) light assign perUse total

end Problem

end VarietyReduction

end Englib

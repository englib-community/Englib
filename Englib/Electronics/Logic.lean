/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Logic.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Logic circuits

## Main definitions

* `Logic.Circuit`: circuit of NAND gates.
* `Logic.Pair`, `Logic.Pair.Check`: do two circuits give the same outputs?
* `Logic.ripple`: adder.

## Main statements

* `Logic.Pair.same`: what the check proves.
* `Logic.ripple_value`: **the adder adds**, for every size.
* `Logic.not_eq`, `and_eq`, `or_eq`: NAND gates make the others.

## Implementation notes

Values only: delays, voltages and manufacturing are not modelled. All inputs are
tried, so the check is slow beyond about 20 inputs.

## Tags

logic, NAND, adder, equivalence

## Summary

- Contents: logic circuits
- Results: **two circuits do the same**; the adder adds

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Logic

/-- NOT from NAND. -/
theorem not_eq (a : Bool) : nand a a = !a := by cases a <;> rfl

/-- AND from NAND. -/
theorem and_eq (a b : Bool) : nand (nand a b) (nand a b) = (a && b) := by
  cases a <;> cases b <;> rfl

/-- OR from NAND. -/
theorem or_eq (a b : Bool) : nand (nand a a) (nand b b) = (a || b) := by
  cases a <;> cases b <;> rfl

namespace Circuit

variable (c : Circuit)

end Circuit

namespace Pair

variable (p : Pair)

instance decidableCheck : Decidable p.Check := by unfold Check; infer_instance

variable {p}

/-- **The circuits give the same outputs for all inputs.** -/
theorem same (h : p.Check) (x : Fin p.inputs → Bool) : p.left.eval x = p.right.eval x := h.2.2 x

end Pair

/-- A full adder adds three bits. -/
theorem full (a b c : Bool) :
    (sumBit a b c).toNat + 2 * (carryBit a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **The adder adds**, for every size. -/
theorem ripple_value (l : List (Bool × Bool)) (c : Bool) :
    value (ripple l c).1 + 2 ^ l.length * (ripple l c).2.toNat =
      value (l.map Prod.fst) + value (l.map Prod.snd) + c.toNat := by
  induction l generalizing c with
  | nil => simp [ripple, value]
  | cons d l ih =>
    have h := ih (carryBit d.1 d.2 c)
    have f := full d.1 d.2 c
    simp only [ripple, value, List.map_cons, List.length_cons, pow_succ]
    linarith

end Logic

end Englib

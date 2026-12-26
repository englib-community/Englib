/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Englib.Core.Units

/-!
# Positivity, non-negativity and range refinements

Proof-carrying subtypes for physical parameters: stiffness `> 0`,
area `> 0`, mass `≥ 0`, damping ratio in `[0, 1]`, … The proof fields are
`Prop`s and are erased at runtime: a `Pos ℚ` is represented exactly like a
`ℚ`.

## Main definitions

* `Pos α`, `NonNeg α`, `InRange lo hi`: subtypes of a linearly ordered field.
* `Pos.toNonNeg`.
* `PosUnit`: a positive conversion factor between units.

## Main statements

* `Pos.ne_zero`: positive values can be divided by.
* `PosUnit.convert_preserves`, `PosUnit.ofUnit_pos`: unit conversion
  preserves positivity.

## Implementation notes

Carriers are linearly ordered fields (`ℚ`, `ℝ`). Floating point is
deliberately **not** covered: `Float` is not an ordered field, and checks on
floating-point data belong to the certificate layer (`Englib.Cert`).

## Tags

positivity, refinement type, physical parameter

## Summary

- Contents: `Pos`, `NonNeg`, `InRange`, `PosUnit`
- Results: closure of positivity, unit conversion round trip
-/

@[expose] public section

namespace Englib

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Strictly positive values. -/
abbrev Pos (α : Type) [Zero α] [LT α] := {x : α // 0 < x}

/-- Non-negative values. -/
abbrev NonNeg (α : Type) [Zero α] [LE α] := {x : α // 0 ≤ x}

/-- Values in the closed interval `[lo, hi]`. -/
abbrev InRange {α : Type} [LE α] (lo hi : α) := {x : α // lo ≤ x ∧ x ≤ hi}

namespace Pos

/-- Positive values are closed under addition. -/
instance : Add (Pos α) := ⟨fun a b => ⟨a.val + b.val, add_pos a.property b.property⟩⟩

/-- Positive values are closed under multiplication. -/
instance : Mul (Pos α) := ⟨fun a b => ⟨a.val * b.val, mul_pos a.property b.property⟩⟩

/-- Positive values are closed under division. -/
instance : Div (Pos α) := ⟨fun a b => ⟨a.val / b.val, div_pos a.property b.property⟩⟩

omit [IsStrictOrderedRing α] in
/-- A positive value is nonzero (so it is safe to divide by). -/
theorem ne_zero (a : Pos α) : a.val ≠ 0 := ne_of_gt a.property

/-- Every positive value is non-negative. -/
def toNonNeg (a : Pos α) : NonNeg α := ⟨a.val, le_of_lt a.property⟩

@[simp] theorem val_add (a b : Pos α) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_mul (a b : Pos α) : (a * b).val = a.val * b.val := rfl

end Pos

namespace NonNeg

/-- Non-negative values are closed under addition. -/
instance : Add (NonNeg α) := ⟨fun a b => ⟨a.val + b.val, add_nonneg a.property b.property⟩⟩

/-- Non-negative values are closed under multiplication. -/
instance : Mul (NonNeg α) := ⟨fun a b => ⟨a.val * b.val, mul_nonneg a.property b.property⟩⟩

end NonNeg

/-- A unit of measure whose SI scale factor is proved positive. -/
structure PosUnit {B : Type} [DimensionBasis B] (d : Dimension B) (α : Type)
    [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    extends MeasureUnit d α where
  /-- The scale factor to SI is strictly positive. -/
  toSI_pos : 0 < toSI

namespace PosUnit

variable {B : Type} [DimensionBasis B] {d : Dimension B}

/-- Round trip: entering `x` in unit `u` and reading it back in `u` gives `x`. -/
@[simp] theorem toUnit_ofUnit (u : PosUnit d α) (x : α) :
    u.toUnit (u.ofUnit x) = x := by
  simp [MeasureUnit.toUnit, MeasureUnit.ofUnit, mul_div_cancel_right₀ x (ne_of_gt u.toSI_pos)]

/-- Converting a value from unit `u` to unit `w` preserves the SI quantity. -/
theorem convert_preserves (u w : PosUnit d α) (x : α) :
    w.ofUnit (w.toUnit (u.ofUnit x)) = u.ofUnit x := by
  simp only [MeasureUnit.toUnit, MeasureUnit.ofUnit]
  congr 1
  exact div_mul_cancel₀ _ (ne_of_gt w.toSI_pos)

/-- Converting a positive value preserves positivity. -/
theorem ofUnit_pos (u : PosUnit d α) {x : α} (hx : 0 < x) : 0 < (u.ofUnit x).val :=
  mul_pos hx u.toSI_pos

end PosUnit

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Combining the peaks of modal responses (SRSS, CQC), with exact bounds: definitions

The definitions of `Englib.Core.Modes.Combination` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ModalCombination

/-- The scale of the rational bounds of `√β`: `√β` is bracketed within `1 / (den β · scale)`. -/
def sqrtScale : Nat := 10 ^ 12

/-- The denominator to which the bounds of `ρ` are rounded outward. -/
def rhoDenominator : Nat := 10 ^ 12

/-- A rational lower bound of `√β`, and an upper one (`Nat.sqrt` of `β` scaled).
Over `Rat`, the model's `sqrtBounds` (`sqrtBoundsQ_eq`). -/
def sqrtBoundsQ (β : Rat) : Rat × Rat :=
  let b := β.den * sqrtScale
  let m := Nat.sqrt (β.num.toNat * β.den * sqrtScale ^ 2)
  ((m : Rat) / b, ((m + 1 : Nat) : Rat) / b)

/-- The denominator of `ρ`. Over `Rat`, the model's `den` (`denQ_eq`); written by hand. -/
def denQ (ζ β : Rat) : Rat := (1 - β ^ 2) ^ 2 + 4 * ζ ^ 2 * β * (1 + β) ^ 2

/-- The factor of `√β` in `ρ`. Over `Rat`, the model's `coef` (`coefQ_eq`); written by hand. -/
def coefQ (ζ β : Rat) : Rat := 8 * ζ ^ 2 * (1 + β) * β / denQ ζ β

/-- `coef · s` rounded down when `s` is a checked lower bound of `√β`, else `0`. Over `Rat`, the
model's `rhoLoOf` (`rhoLoOfQ_eq`); written by hand. -/
def rhoLoOfQ (c s β : Rat) : Rat :=
  if 0 ≤ s ∧ s ^ 2 ≤ β then max 0 (((c * s * rhoDenominator).floor : Rat) / rhoDenominator)
  else 0

/-- A lower bound of `ρ ζ β`. Over `Rat`, the model's `rhoLo` (`rhoLoQ_eq`); written by hand. -/
def rhoLoQ (ζ β : Rat) : Rat := rhoLoOfQ (coefQ ζ β) (sqrtBoundsQ β).1 β

/-- `coef · s` rounded up when `s` is a checked upper bound of `√β`, else `1`. Over `Rat`, the
model's `rhoHiOf` (`rhoHiOfQ_eq`); written by hand. -/
def rhoHiOfQ (c s β : Rat) : Rat :=
  if 0 ≤ s ∧ β ≤ s ^ 2 then
    min 1 (((-(-(c * s * rhoDenominator)).floor : Int) : Rat) / rhoDenominator)
  else 1

/-- An upper bound of `ρ ζ β`. Over `Rat`, the model's `rhoHi` (`rhoHiQ_eq`); written by hand. -/
def rhoHiQ (ζ β : Rat) : Rat := rhoHiOfQ (coefQ ζ β) (sqrtBoundsQ β).2 β

/-- The checked lower bound of every `ρᵢⱼ`, for exact frequencies `ω` (the model's `loQ`,
`loBound_eq`). -/
def loBound {n : Nat} (ζ : Rat) (ω : Fin n → Rat) (i j : Fin n) : Rat := rhoLoQ ζ (ω j / ω i)

/-- The checked upper bound of every `ρᵢⱼ` (the model's `hiQ`, `hiBound_eq`). -/
def hiBound {n : Nat} (ζ : Rat) (ω : Fin n → Rat) (i j : Fin n) : Rat := rhoHiQ ζ (ω j / ω i)

/-- Upper bound of `Σ ρᵢⱼ rᵢ rⱼ`. Over `Rat`, the model's `upperSum` (`upperSumQ_eq`); written
by hand. -/
def upperSumQ {n : Nat} (lo hi : Fin n → Fin n → Rat) (r : Fin n → Rat) : Rat :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (if 0 ≤ r i * r j then hi i j else lo i j) * (r i * r j)).sum).sum

/-- Lower bound of `Σ ρᵢⱼ rᵢ rⱼ`. Over `Rat`, the model's `lowerSum` (`lowerSumQ_eq`); written
by hand. -/
def lowerSumQ {n : Nat} (lo hi : Fin n → Fin n → Rat) (r : Fin n → Rat) : Rat :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (if 0 ≤ r i * r j then lo i j else hi i j) * (r i * r j)).sum).sum

end ModalCombination

end Englib


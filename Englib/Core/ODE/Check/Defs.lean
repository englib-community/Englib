/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Slope.Defs

/-!
# Checking a trajectory with formulas: definitions

The definitions of `Englib.Core.ODE.Check` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODECheck

/-- Slope of the solver's line on a step from `a` to `b`. -/
def dir {n : Nat} (a b : Rat) (y0 y1 : Fin n → Rat) : Fin n → Rat :=
  fun j => (y1 j - y0 j) / (b - a)

/-- Lowest state values on a step, minus `r`. -/
def lowOf {n : Nat} (y0 y1 : Fin n → Rat) (r : Rat) : Fin n → Rat := fun j => min (y0 j) (y1 j) - r

/-- Highest state values on a step, plus `r`. -/
def highOf {n : Nat} (y0 y1 : Fin n → Rat) (r : Rat) : Fin n → Rat := fun j => max (y0 j) (y1 j) + r

/-- The error allowed on step `i`: the larger of the errors at its two ends. -/
def stepErr (E : Nat → Rat) (i : Nat) : Rat := max (E i) (E (i + 1))

/-- The limit check: on every step, the lowest value minus the error stays above `low j`, and the
highest value plus the error below `high j` (where given). -/
def LimitsOk {n : Nat} (N : Nat) (Y : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) :
    Prop :=
  ∀ i < N, ∀ j : Fin n, (∀ l ∈ low j, l ≤ lowOf (Y i) (Y (i + 1)) (stepErr E i) j) ∧
    (∀ u ∈ high j, highOf (Y i) (Y (i + 1)) (stepErr E i) j ≤ u)

instance {n : Nat} (N : Nat) (Y : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) :
    Decidable (LimitsOk N Y E low high) := by
  unfold LimitsOk; infer_instance

end ODECheck

end Englib

namespace Englib

namespace ODECheck

/-- Range of input `j` of a step: the state ranges, the time range, then the parameter ranges. -/
def boxAt (n : Nat) (lo hi : Fin n → Rat) (tI : Interval Rat) (params : Array (Interval Rat))
    (j : Nat) :
    Interval Rat :=
  if h : j < n then ⟨lo ⟨j, h⟩, hi ⟨j, h⟩⟩ else if j = n then tI else params.getD (j - n - 1) ⟨0, 0⟩

/-- The input ranges of a step. -/
def box (n : Nat) (lo hi : Fin n → Rat) (tI : Interval Rat) (params : Array (Interval Rat)) :
    Array (Interval Rat) :=
  Array.ofFn fun j : Fin (n + 1 + params.size) => boxAt n lo hi tI params j

/-- Largest size of a slope range (`0` when there is none).
Over `Rat`, the model's `absHi` (`absHiQ_eq`). -/
def absHiQ : Option (Interval Rat) → Rat
  | some S => max (S.lo).abs (S.hi).abs
  | none => 0

/-- The defect check for one formula: on the box, it lies within `ε` of `c`.
Over `Rat`, the model's `DefectAt` (`DefectAtQ_eq`). -/
def DefectAtQ (f : Formula) (bx : Array (Interval Rat)) (c ε : Rat) : Prop :=
  match Formula.encloseQ bx f with
  | some J => c - ε ≤ J.lo ∧ J.hi ≤ c + ε
  | none => False

instance (f : Formula) (bx : Array (Interval Rat)) (c ε : Rat) : Decidable
    (DefectAtQ f bx c ε) := by
  unfold DefectAtQ; split <;> infer_instance

/-- The defect check: on the box, each formula lies within `ε` of `d`.
Over `Rat`, the model's `DefectOk` (`DefectOkQ_eq`). -/
def DefectOkQ {n : Nat} (fs : Fin n → Formula) (bx : Array (Interval Rat)) (d : Fin n → Rat)
    (ε : Rat) :
    Prop :=
  ∀ i, DefectAtQ (fs i) bx (d i) ε

instance {n : Nat} (fs : Fin n → Formula) (bx : Array (Interval Rat)) (d : Fin n → Rat) (ε : Rat) :
    Decidable (DefectOkQ fs bx d ε) := by
  unfold DefectOkQ; infer_instance

/-- Highest end of a slope range (`0` when there is none). -/
def hiOf : Option (Interval Rat) → Rat
  | some S => S.hi
  | none => 0

/-- How fast formula `i` can push its own state value `i` away, from its slope in value `j`: the
highest slope for `j = i` (which can be below 0, a pull back), the largest size for `j ≠ i`.
Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ {n : Nat} (fs : Fin n → Formula) (bx : Array (Interval Rat)) (i j : Fin n) : Rat :=
  if j = i then hiOf (Formula.slopeQ bx j (fs i)) else absHiQ (Formula.slopeQ bx j (fs i))

/-- The rate check: every slope range in a state value exists, and for each formula the rates add
up to at most `μ` (`μ` may be below 0: then errors shrink).
Over `Rat`, the model's `RateOk` (`RateOkQ_eq`). -/
def RateOkQ {n : Nat} (fs : Fin n → Formula) (bx : Array (Interval Rat)) (μ : Rat) : Prop :=
  ∀ i, (∀ j : Fin n, (Formula.slopeQ bx j (fs i)).isSome) ∧
    (List.ofFn fun j => rateQ fs bx i j).sum ≤ μ

instance {n : Nat} (fs : Fin n → Formula) (bx : Array (Interval Rat)) (μ : Rat) :
    Decidable (RateOkQ fs bx μ) := by
  unfold RateOkQ; infer_instance

/-- An exact upper bound of the Grönwall bound `δ e^{K h} + ε (e^{K h} − 1) / K`, with `expHi`.
Over `Rat`, the model's `gbHi` (`gbHiQ_eq`). -/
def gbHiQ (δ K ε h : Rat) : Rat :=
  δ * ExpBounds.expHiQ (K * h) + ε / K * (ExpBounds.expHiQ (K * h) - 1)

/-- An exact upper bound of the Grönwall bound for any `K`: `δ + ε h` when `K = 0`, `gbHi` when
`K > 0`, and for `K < 0` the same formula with a lower bound of `exp` in the second term (which
is multiplied by `ε / K ≤ 0`). Over `Rat`, the model's `gbUp` (`gbUpQ_eq`). -/
def gbUpQ (δ K ε h : Rat) : Rat := if K = 0 then δ + ε * h else if 0 < K then gbHiQ δ K ε h else
  δ * ExpBounds.expHiQ (K * h) + ε / K * (ExpBounds.expLoQ (K * h) - 1)

/-- The checks of one step from `(a, y0)` to `(b, y1)`: start error `δ > 0`, defect `ε`, rate
`K` (any sign), tube radius `R`, end error `e`; both errors stay below `R`.
Over `Rat`, the model's `StepOk` (`StepOkQ_eq`). -/
def StepOkQ {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 y1 : Fin n → Rat) (δ ε K R e : Rat) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧
    DefectOkQ fs (box n (lowOf y0 y1 0) (highOf y0 y1 0) ⟨a, b⟩ params) (dir a b y0 y1) ε ∧
    RateOkQ fs (box n (lowOf y0 y1 R) (highOf y0 y1 R) ⟨a, b⟩ params) K ∧
    gbUpQ δ K ε (b - a) ≤ e ∧ δ < R ∧ e < R

instance {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 y1 : Fin n → Rat) (δ ε K R e : Rat) : Decidable
        (StepOkQ fs params a b y0 y1 δ ε K R e) := by
  unfold StepOkQ; infer_instance

/-- A trajectory: `N` steps between times `T 0 < … < T N` and states `Y 0, …, Y N`, with error
bounds `E i` at the times, defects `Eps i` and Lipschitz bounds `Ks i` on the steps, all checked.
Over `Rat`, the model's `TrajOk` (`TrajOkQ_eq`). -/
def TrajOkQ {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (N : Nat)
    (T : Nat → Rat)
    (Y : Nat → Fin n → Rat) (E Eps Ks : Nat → Rat) (R : Rat) : Prop :=
  ∀ i < N, StepOkQ fs params (T i) (T (i + 1)) (Y i) (Y (i + 1)) (E i) (Eps i) (Ks i) R (E (i + 1))

instance {n : Nat} (fs : Fin n → Formula) (params : Array (Interval Rat)) (N : Nat) (T : Nat → Rat)
    (Y : Nat → Fin n → Rat) (E Eps Ks : Nat → Rat) (R : Rat) :
    Decidable (TrajOkQ fs params N T Y E Eps Ks R) := by
  unfold TrajOkQ; infer_instance

end ODECheck

end Englib

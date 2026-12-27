/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Check.Defs

/-!
# Trajectories in new coordinates: definitions

The definitions of `Englib.Core.ODE.Coord` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace Formula

/-- A formula with each input `j` replaced by the formula `σ j`. -/
def subst (σ : Nat → Formula) : Formula → Formula
  | var i => σ i
  | const q => const q
  | add a b => add (subst σ a) (subst σ b)
  | sub a b => sub (subst σ a) (subst σ b)
  | mul a b => mul (subst σ a) (subst σ b)
  | div a b => div (subst σ a) (subst σ b)
  | neg a => neg (subst σ a)
  | pow a k => pow (subst σ a) k
  | sqrt a => sqrt (subst σ a)
  | exp a => exp (subst σ a)
  | log a => log (subst σ a)
  | pi => pi
  | sin a => sin (subst σ a)
  | cos a => cos (subst σ a)
  | table a pts => table (subst σ a) pts
  | table2 a b rows => table2 (subst σ a) (subst σ b) rows
  | curve a pts => curve (subst σ a) pts
  | curve2 a b rows => curve2 (subst σ a) (subst σ b) rows
  | atan a => atan (subst σ a)
  | asin a => asin (subst σ a)
  | minOf a b => minOf (subst σ a) (subst σ b)
  | maxOf a b => maxOf (subst σ a) (subst σ b)
  | absOf a => absOf (subst σ a)

/-- The formula `c₀ g₀ + … + cₙ₋₁ gₙ₋₁`. -/
def combo {n : Nat} (c : Fin n → Rat) (gs : Fin n → Formula) : Formula :=
  (List.finRange n).foldr (fun k acc => add (mul (const (c k)) (gs k)) acc) (const 0)

end Formula

namespace ODECoord

open ODECheck

variable {n : Nat}

/-- The inputs after the substitution: input `j < n` becomes row `j` of `P` times the new
coordinates; the time and the parameters stay. -/
def sub (P : Fin n → Fin n → Rat) : Nat → Formula := fun j =>
  if h : j < n then Formula.combo (P ⟨j, h⟩) (fun k => .var k) else .var j

/-- The right-hand sides in the new coordinates: `G = Q F(t, P w)`. -/
def Gs (P Q : Fin n → Fin n → Rat) (fs : Fin n → Formula) : Fin n → Formula :=
  fun i => Formula.combo (Q i) (fun k => (fs k).subst (sub P))

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

end ODECoord

end Englib

namespace Englib

namespace ODECoord

open ODECheck

variable {n : Nat}

/-- A matrix times a vector, in `Rat`. Over `Rat`, the model's `mvQ` (`mvQQ_eq`). -/
def mvQQ (M : Fin n → Fin n → Rat) (v : Fin n → Rat) : Fin n → Rat :=
  fun i => (List.ofFn fun k => M i k * v k).sum

/-- `P Q = I`. Over `Rat`, the model's `IsInv` (`IsInvQ_eq`). -/
def IsInvQ (P Q : Fin n → Fin n → Rat) : Prop :=
  ∀ i j, (List.ofFn fun k => P i k * Q k j).sum = if i = j then 1 else 0

instance (P Q : Fin n → Fin n → Rat) : Decidable (IsInvQ P Q) := by unfold IsInvQ; infer_instance

/-- The largest size of `σ + τ` for `σ` and `τ` in two ranges (`0` if a range is missing).
Over `Rat`, the model's `pairAbs` (`pairAbsQ_eq`). -/
def pairAbsQ : Option (Interval Rat) → Option (Interval Rat) → Rat
  | some a, some b => max (a.lo + b.lo).abs (a.hi + b.hi).abs
  | _, _ => 0

/-- How much values `i` and `j` push each other apart: the largest size of the sum of the slope
of formula `i` in value `j` and of formula `j` in value `i` (`0` for `j = i`). In a turning motion
the two slopes nearly cancel. Over `Rat`, the model's `cross` (`crossQ_eq`). -/
def crossQ (fs : Fin n → Formula) (bx : Array (Interval Rat)) (i j : Fin n) : Rat :=
  if j = i then 0 else pairAbsQ (Formula.slopeQ bx j (fs i)) (Formula.slopeQ bx i (fs j))

/-- How fast value `i` can move away: its highest slope in itself plus half the pushes.
Over `Rat`, the model's `rateE` (`rateEQ_eq`). -/
def rateEQ (fs : Fin n → Formula) (bx : Array (Interval Rat)) (i : Fin n) : Rat :=
  hiOf (Formula.slopeQ bx i (fs i)) + ((List.ofFn fun j => crossQ fs bx i j).sum) / 2

/-- The rate check: every slope range in a state value exists, and every `rateE` is at most `μ`
(`μ` may be below 0: then errors shrink). Over `Rat`, the model's `RateOkE` (`RateOkEQ_eq`). -/
def RateOkEQ (fs : Fin n → Formula) (bx : Array (Interval Rat)) (μ : Rat) : Prop :=
  (∀ i j : Fin n, (Formula.slopeQ bx j (fs i)).isSome) ∧ ∀ i, rateEQ fs bx i ≤ μ

instance (fs : Fin n → Formula) (bx : Array (Interval Rat)) (μ : Rat) :
    Decidable (RateOkEQ fs bx μ) := by unfold RateOkEQ; infer_instance

/-- The checks of one step in the new coordinates, from `(a, y0)` to `(b, y1)`: start error
`δ > 0`, defect `ε` per value (so at most `n ε` as a length), rate `K` (any sign), tube radius `R`,
end error `e`. Over `Rat`, the model's `StepOkE` (`StepOkEQ_eq`). -/
def StepOkEQ (gs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 y1 : Fin n → Rat) (δ ε K R e : Rat) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧
    DefectOkQ gs (box n (lowOf y0 y1 0) (highOf y0 y1 0) ⟨a, b⟩ params) (dir a b y0 y1) ε ∧
    RateOkEQ gs (box n (lowOf y0 y1 R) (highOf y0 y1 R) ⟨a, b⟩ params) K ∧
    gbUpQ δ K (n * ε) (b - a) ≤ e ∧ δ < R ∧ e < R

instance (gs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat) (y0 y1 : Fin n → Rat)
    (δ ε K R e : Rat) : Decidable (StepOkEQ gs params a b y0 y1 δ ε K R e) := by
  unfold StepOkEQ; infer_instance

/-- Sum of the sizes of row `j` of `P`: a change of length `r` in the new coordinates changes
state value `j` by at most this times `r`. Over `Rat`, the model's `rowAbs` (`rowAbsQ_eq`). -/
def rowAbsQ (P : Fin n → Fin n → Rat) (j : Fin n) : Rat := (List.ofFn fun k => (P j k).abs).sum

/-- Sum of the sizes of all entries of `Q`: a change of at most `r` in every state value changes
the new coordinates by a length of at most this times `r`.
Over `Rat`, the model's `allAbs` (`allAbsQ_eq`). -/
def allAbsQ (Q : Fin n → Fin n → Rat) : Rat :=
  (List.ofFn fun i => (List.ofFn fun k => (Q i k).abs).sum).sum

/-- A trajectory in new coordinates: `P Q = I`, the start error `δ` of the state becomes
`allAbs Q · δ ≤ E 0`, and every step passes its checks in the new coordinates.
Over `Rat`, the model's `TrajOkE` (`TrajOkEQ_eq`). -/
def TrajOkEQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (N : Nat) (T : Nat → Rat) (Y : Nat → Fin n → Rat) (δ : Rat) (E Eps Ks : Nat → Rat)
        (R : Rat) : Prop :=
  IsInvQ P Q ∧ allAbsQ Q * δ ≤ E 0 ∧
    ∀ i < N, StepOkEQ (Gs P Q fs) params (T i) (T (i + 1)) (mvQQ Q (Y i)) (mvQQ Q (Y (i + 1)))
      (E i) (Eps i) (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (N : Nat) (T : Nat → Rat) (Y : Nat → Fin n → Rat) (δ : Rat) (E Eps Ks : Nat → Rat) (R : Rat) :
    Decidable (TrajOkEQ fs P Q params N T Y δ E Eps Ks R) := by
  unfold TrajOkEQ; infer_instance

/-- The limit check in the state: on step `i`, value `j` of the line, widened by `rowAbs P j`
times the step's error, stays within the limits.
Over `Rat`, the model's `LimitsOkE` (`LimitsOkEQ_eq`). -/
def LimitsOkEQ (P : Fin n → Fin n → Rat) (N : Nat) (Y : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowOf (Y i) (Y (i + 1)) (rowAbsQ P j * stepErr E i) j) ∧
    (∀ u ∈ high j, highOf (Y i) (Y (i + 1)) (rowAbsQ P j * stepErr E i) j ≤ u)

instance (P : Fin n → Fin n → Rat) (N : Nat) (Y : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) : Decidable (LimitsOkEQ P N Y E low high) := by
  unfold LimitsOkEQ; infer_instance

end ODECoord

end Englib

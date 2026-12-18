/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Coord.Defs

/-!
# Trajectories drawn as curves: definitions

The definitions of `Englib.Core.ODE.Path` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODEPath

variable {n : Nat}

/-- The bend of the parabola part of the path: `2 y0 + 2 y1 − 4 ym` (`0` when `ym` is the middle
of the line). -/
def bend (y0 ym y1 : Fin n → Rat) : Fin n → Rat := fun j => 2 * y0 j + 2 * y1 j - 4 * ym j

/-- The cubic term stays within `1/10` of 0 on the step (its true largest size is `√3/18`, about
0.096). -/
def cubMax : Rat := 1 / 10

end ODEPath

end Englib

namespace Englib

namespace ODEPath

open ODECheck ODECoord

variable {n : Nat}

/-- `frac a b t` as a formula of input `n` (the time). -/
def fracF (n : Nat) (a b : Rat) : Formula := .mul (.const (1 / (b - a))) (.sub (.var n) (.const a))

/-- Value `j` of the path as a formula of the time. -/
def pathF (a b : Rat) (y0 ym yc y1 : Fin n → Rat) (j : Fin n) : Formula :=
  .add (.add (.add (.const (y0 j)) (.mul (fracF n a b) (.const (y1 j - y0 j))))
    (.mul (.mul (fracF n a b) (.sub (fracF n a b) (.const 1))) (.const (bend y0 ym y1 j))))
    (.mul (.mul (.mul (fracF n a b) (.sub (fracF n a b) (.const 1)))
      (.sub (.mul (.const 2) (fracF n a b)) (.const 1))) (.const (yc j)))

/-- Value `j` of the slope of the path as a formula of the time. -/
def pathF' (a b : Rat) (y0 ym yc y1 : Fin n → Rat) (j : Fin n) : Formula :=
  .mul (.const (1 / (b - a))) (.add (.add (.const (y1 j - y0 j))
    (.mul (.sub (.mul (.const 2) (fracF n a b)) (.const 1)) (.const (bend y0 ym y1 j))))
    (.mul (.add (.mul (.const 6) (.mul (fracF n a b) (.sub (fracF n a b) (.const 1))))
      (.const 1)) (.const (yc j))))

/-- The inputs along the path: state value `j` becomes value `j` of the path. -/
def along (a b : Rat) (y0 ym yc y1 : Fin n → Rat) : Nat → Formula := fun j =>
  if h : j < n then pathF a b y0 ym yc y1 ⟨j, h⟩ else .var j

/-- **The miss of the path in equation `i`**, as a formula of the time (and parameters):
`Fᵢ(t, y(t)) − yᵢ'(t)`. -/
def defF (fs : Fin n → Formula) (a b : Rat) (y0 ym yc y1 : Fin n → Rat) (i : Fin n) : Formula :=
  .sub ((fs i).subst (along a b y0 ym yc y1)) (pathF' a b y0 ym yc y1 i)

/-- The ranges used for the defect: the state values at `0` (they no longer appear), the given
time range, and the parameters. -/
def tbox (n : Nat) (tI : Interval Rat) (params : Array (Interval Rat)) : Array (Interval Rat) :=
  box n (fun _ => 0) (fun _ => 0) tI params

end ODEPath

end Englib

namespace Englib

namespace ODEPath

variable {n : Nat}

end ODEPath

end Englib

namespace Englib

namespace ODEPath

open ODECheck ODECoord

variable {n : Nat}

/-- A low bound of the path on the step, minus `r`: the lower end, minus a quarter of the bend
when the path bends up (it can then dip below its ends), minus `cubMax` times the cubic part.
Over `Rat`, the model's `lowQ` (`lowQQ_eq`). -/
def lowQQ (y0 ym yc y1 : Fin n → Rat) (r : Rat) : Fin n → Rat := fun j =>
  min (y0 j) (y1 j) - max (bend y0 ym y1 j) 0 / 4 - cubMax * (yc j).abs - r

/-- A high bound of the path on the step, plus `r`: the higher end, plus a quarter of the bend
when the path bends down (it can then rise above its ends), plus `cubMax` times the cubic part.
Over `Rat`, the model's `highQ` (`highQQ_eq`). -/
def highQQ (y0 ym yc y1 : Fin n → Rat) (r : Rat) : Fin n → Rat := fun j =>
  max (y0 j) (y1 j) + max (-bend y0 ym y1 j) 0 / 4 + cubMax * (yc j).abs + r

/-- The defect check for equation `i`: at the middle of the step the miss lies in `J`, its slope
in time on the step lies in `S`, and `|J| + |S| (b − a) / 2 ≤ ε`.
Over `Rat`, the model's `DefectAtQ` (`DefectAtQQ_eq`). -/
def DefectAtQQ (f : Formula) (n : Nat) (a b : Rat) (params : Array (Interval Rat))
    (ε : Rat) : Prop :=
  match Formula.encloseQ (tbox n ⟨(a + b) / 2, (a + b) / 2⟩ params) f,
    Formula.slopeQ (tbox n ⟨a, b⟩ params) n f with
  | some J, some S => absHiQ (some J) + absHiQ (some S) * ((b - a) / 2) ≤ ε
  | _, _ => False

instance (f : Formula) (n : Nat) (a b : Rat) (params : Array (Interval Rat)) (ε : Rat) :
    Decidable (DefectAtQQ f n a b params ε) := by
  unfold DefectAtQQ; split <;> infer_instance

/-- The defect check of formula `f` on `[a, b]` cut in half `d` times (`2^d` pieces of equal
length): `DefectAtQ` on every piece. Small pieces make the part of the bound that comes from the
slope in time small. Over `Rat`, the model's `DefectCut` (`DefectCutQ_eq`). -/
def DefectCutQ (f : Formula) (n : Nat) (params : Array (Interval Rat)) (ε : Rat) :
    Nat → Rat → Rat → Prop
  | 0, a, b => DefectAtQQ f n a b params ε
  | d + 1, a, b => DefectCutQ f n params ε d a ((a + b) / 2) ∧
      DefectCutQ f n params ε d ((a + b) / 2) b

instance decDefectCutQ (f : Formula) (n : Nat) (params : Array (Interval Rat)) (ε : Rat) :
    ∀ d a b, Decidable (DefectCutQ f n params ε d a b)
  | 0, a, b => by unfold DefectCutQ; infer_instance
  | d + 1, a, b => by
    unfold DefectCutQ
    exact @instDecidableAnd _ _ (decDefectCutQ f n params ε d _ _)
      (decDefectCutQ f n params ε d _ _)

/-- The defect check of a step, cut in half `d` times: every equation misses by at most `ε`.
Over `Rat`, the model's `DefectQ` (`DefectQQ_eq`). -/
def DefectQQ (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat) (d : Nat) (ε : Rat) : Prop :=
  ∀ i, DefectCutQ (defF fs a b y0 ym yc y1 i) n params ε d a b

instance (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat) (d : Nat) (ε : Rat) :
    Decidable (DefectQQ fs params a b y0 ym yc y1 d ε) := by
  unfold DefectQQ; infer_instance

/-- The checks of one step on a path, errors measured by their largest value: start error
`δ > 0`, defect `ε`, rate `K` (any sign), tube radius `R`, end error `e`.
Over `Rat`, the model's `StepOkQ` (`StepOkQQ_eq`). -/
def StepOkQQ (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat) (d : Nat) (δ ε K R e : Rat) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧ DefectQQ fs params a b y0 ym yc y1 d ε ∧
    RateOkQ fs (box n (lowQQ y0 ym yc y1 R) (highQQ y0 ym yc y1 R) ⟨a, b⟩ params) K ∧
    gbUpQ δ K ε (b - a) ≤ e ∧ δ < R ∧ e < R

instance (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat)
    (d : Nat) (δ ε K R e : Rat) : Decidable (StepOkQQ fs params a b y0 ym yc y1 d δ ε K R e) := by
  unfold StepOkQQ; infer_instance

/-- The same, errors measured as one length (for the system in new coordinates): defect `ε` in
each value, so `n ε` as a length, and the rate of `ODECoord.RateOkE`.
Over `Rat`, the model's `StepOkQE` (`StepOkQEQ_eq`). -/
def StepOkQEQ (gs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat) (d : Nat) (δ ε K R e : Rat) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧ DefectQQ gs params a b y0 ym yc y1 d ε ∧
    RateOkEQ gs (box n (lowQQ y0 ym yc y1 R) (highQQ y0 ym yc y1 R) ⟨a, b⟩ params) K ∧
    gbUpQ δ K (n * ε) (b - a) ≤ e ∧ δ < R ∧ e < R

instance (gs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat)
    (d : Nat) (δ ε K R e : Rat) : Decidable (StepOkQEQ gs params a b y0 ym yc y1 d δ ε K R e) := by
  unfold StepOkQEQ; infer_instance

/-- A trajectory of paths, errors measured by their largest value: times `T`, states `Y`,
middle states `M`, start error `δ ≤ E 0`, and every step checked.
Over `Rat`, the model's `TrajOkQ` (`TrajOkQQ_eq`). -/
def TrajOkQQ (fs : Fin n → Formula) (params : Array (Interval Rat)) (N : Nat) (T : Nat → Rat)
    (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat) (E Eps Ks : Nat → Rat)
        (R : Rat) : Prop :=
  δ ≤ E 0 ∧ ∀ i < N, StepOkQQ fs params (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) (Dp i)
    (E i) (Eps i)
    (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (params : Array (Interval Rat)) (N : Nat) (T : Nat → Rat)
    (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat) (E Eps Ks : Nat → Rat) (R : Rat) :
    Decidable (TrajOkQQ fs params N T Y M C Dp δ E Eps Ks R) := by
  unfold TrajOkQQ; infer_instance

/-- A trajectory of paths in new coordinates `x = P w`, `w = Q x`: `P Q = I`, the start error
`δ` of the state becomes `allAbs Q · δ ≤ E 0`, and every step is checked in the new coordinates.
Over `Rat`, the model's `TrajOkQE` (`TrajOkQEQ_eq`). -/
def TrajOkQEQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (N : Nat) (T : Nat → Rat) (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat)
        (E Eps Ks : Nat → Rat)
    (R : Rat) : Prop :=
  IsInvQ P Q ∧ allAbsQ Q * δ ≤ E 0 ∧
    ∀ i < N, StepOkQEQ (Gs P Q fs) params (T i) (T (i + 1)) (mvQQ Q (Y i)) (mvQQ Q (M i)) (mvQQ Q
        (C i))
      (mvQQ Q (Y (i + 1))) (Dp i) (E i) (Eps i) (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (N : Nat) (T : Nat → Rat) (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat)
        (E Eps Ks : Nat → Rat) (R : Rat) :
    Decidable (TrajOkQEQ fs P Q params N T Y M C Dp δ E Eps Ks R) := by
  unfold TrajOkQEQ; infer_instance

/-- The limit check: on step `i`, value `j` of the path, widened by `w j` times the step's
error, stays within the limits (`w j = 1` for the largest value, `rowAbs P j` in new
coordinates). Over `Rat`, the model's `LimitsOkQ` (`LimitsOkQQ_eq`). -/
def LimitsOkQQ (w : Fin n → Rat) (N : Nat) (Y M C : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowQQ (Y i) (M i) (C i) (Y (i + 1)) (w j * stepErr E i) j) ∧
    (∀ u ∈ high j, highQQ (Y i) (M i) (C i) (Y (i + 1)) (w j * stepErr E i) j ≤ u)

instance (w : Fin n → Rat) (N : Nat) (Y M C : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) : Decidable (LimitsOkQQ w N Y M C E low high) := by
  unfold LimitsOkQQ; infer_instance

end ODEPath

end Englib

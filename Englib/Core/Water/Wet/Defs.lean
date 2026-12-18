/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Water.Defs

/-!
# Wet steam (IAPWS-IF97 on the saturation line): definitions

The definitions of `Englib.Core.Water.Wet` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace IF97

/-- `Σ c a ^ k` at a rational `a`. -/
def polyEvalQ : List (Rat × Nat) → Rat → Rat
  | [], _ => 0
  | c :: cs, a => c.1 * a ^ c.2 + polyEvalQ cs a

/-- Region 1, Eq. (7) with Table 3: the enthalpy at temperature `T` as `Σ c (7.1 - π) ^ I`. -/
def coeffs1 (T : Rat) : List (Rat × Nat) :=
  region1.map fun t =>
    (1386 / T * gasConstant * T * (t.n * t.J * (1386 / T - 1222 / 1000) ^ (t.J - 1)), t.I.toNat)

/-- Region 2, Eq. (15) with Table 12: the enthalpy at temperature `T` as `Σ c π ^ I`; the first
term is the ideal-gas part, which does not depend on the pressure. -/
def coeffs2 (T : Rat) : List (Rat × Nat) :=
  (540 / T * gasConstant * T *
      (region2Ideal.map fun t => t.n * t.J * (540 / T) ^ (t.J - 1)).sum, 0) ::
    region2.map fun t =>
      (540 / T * gasConstant * T * (t.n * t.J * (540 / T - 1 / 2) ^ (t.J - 1)), t.I.toNat)

namespace Wet

/-- `lo ≤ satBeta T`, from rationals only (see `le_satBeta`). -/
def Below (T lo : Rat) : Prop :=
  0 ≤ lo ∧ 0 ≤ 2 * coefC T + lo * coefB T ∧ lo ^ 2 * disc T ≤ (2 * coefC T + lo * coefB T) ^ 2

/-- `satBeta T ≤ hi`, from rationals only (see `satBeta_le`). -/
def Above (T hi : Rat) : Prop :=
  0 ≤ hi ∧ (2 * coefC T + hi * coefB T ≤ 0 ∨ (2 * coefC T + hi * coefB T) ^ 2 ≤ hi ^ 2 * disc T)

instance (T lo : Rat) : Decidable (Below T lo) := by unfold Below; infer_instance

instance (T hi : Rat) : Decidable (Above T hi) := by unfold Above; infer_instance

/-- Width, in `7.1 - π`, of the pressure interval `pc ± w`. -/
def w1 (w : Rat) : Rat := w / (1653 / 100)

/-- Centre, in `7.1 - π`. -/
def a1 (pc : Rat) : Rat := 71 / 10 - pc / (1653 / 100)

/-- Centre of the bounds of the wet enthalpy. -/
def center (T x pc : Rat) : Rat :=
  (1 - x) * polyEvalQ (coeffs1 T) (a1 pc) + x * polyEvalQ (coeffs2 T) pc

/-- **Exact data that bound the wet steam enthalpy**: `T` in range, the saturation pressure between
`lo ^ 4` and `hi ^ 4`, inside `pc ± w`, and the dryness between 0 and 1. -/
def Box (T x lo hi pc w : Rat) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 62315 / 100 ∧ SatOk T ∧ Below T lo ∧ Above T hi ∧ 0 ≤ w ∧
    pc - w ≤ lo ^ 4 ∧ hi ^ 4 ≤ pc + w ∧ 0 ≤ x ∧ x ≤ 1

instance (T x lo hi pc w : Rat) : Decidable (Box T x lo hi pc w) := by unfold Box; infer_instance

end Wet

end IF97

end Englib

namespace Englib

namespace IF97

/-- `Σ |c| k M ^ (k - 1)`: how fast `polyEval` can change while `|a| ≤ M`.
Over `Rat`, the model's `polyLip` (`polyLipQ_eq`). -/
def polyLipQ : List (Rat × Nat) → Rat → Rat
  | [], _ => 0
  | c :: cs, M => (c.1).abs * c.2 * M ^ (c.2 - 1) + polyLipQ cs M

namespace Wet

/-- Half width of the bounds of the wet enthalpy. Over `Rat`, the model's `err` (`errQ_eq`). -/
def errQ (T x pc w : Rat) : Rat :=
  (1 - x) * (polyLipQ (coeffs1 T) ((a1 pc).abs + w1 w) * w1 w) + x * (polyLipQ (coeffs2 T)
      ((pc).abs + w) * w)

end Wet

end IF97

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.CancerRisk.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Excess cancer risk from exposure

Exposure to the concentration `C` with the intake rate `IR`, the exposure frequency `EF` and
duration `ED`, for the body weight `BW` averaged over the time `AT`, gives the chronic daily intake
`C IR EF ED / (BW AT)`; times the slope factor `SF` it is the excess lifetime cancer risk. A lower
concentration never raises the risk.

## Main definitions

* `CancerRisk.intake`.
* `CancerRisk.risk`.

## Main statements

* `CancerRisk.risk_mono`: **a higher concentration, a higher risk**.

## Implementation notes

The linear low-dose model; the slope factor, the exposure values and the acceptable risk come
from the authority whose method is used, not from this module.

## Tags

risk assessment, cancer slope factor, chronic daily intake, exposure

## Summary

- Contents: excess cancer risk from a chronic exposure
- Results: **a higher concentration, a higher risk**

## Field

ANZSRC 2020 `401104`
-/

@[expose] public section

namespace Englib

namespace CancerRisk

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Chronic daily intake (mg/(kg day)). -/
def intake (C IR EF ED BW AT : K) : K := C * IR * EF * ED / (BW * AT)

/-- The checker's `intakeQ` (over `ℚ`, in `Defs`) is `intake`. -/
theorem intakeQ_eq (C IR EF ED BW AT : ℚ) :
    intakeQ C IR EF ED BW AT = intake C IR EF ED BW AT := rfl

/-- Excess lifetime risk: slope factor `SF` ((mg/(kg day))⁻¹). -/
def risk (SF C IR EF ED BW AT : K) : K := SF * intake C IR EF ED BW AT

/-- The checker's `riskQ` (over `ℚ`, in `Defs`) is `risk`. -/
theorem riskQ_eq (SF C IR EF ED BW AT : ℚ) :
    riskQ SF C IR EF ED BW AT = risk SF C IR EF ED BW AT := by simp only [riskQ, risk, intakeQ_eq]

/-- **A higher concentration, a higher risk.** -/
theorem risk_mono {SF C C' IR EF ED BW AT : K} (hSF : 0 ≤ SF) (hx : 0 ≤ IR * EF * ED)
    (hd : 0 < BW * AT) (h : C ≤ C') : risk SF C IR EF ED BW AT ≤ risk SF C' IR EF ED BW AT := by
  unfold risk intake
  apply mul_le_mul_of_nonneg_left _ hSF
  apply div_le_div_of_nonneg_right _ hd.le
  have := mul_le_mul_of_nonneg_right h hx
  linarith [show C * IR * EF * ED = C * (IR * EF * ED) by ring,
    show C' * IR * EF * ED = C' * (IR * EF * ED) by ring]

end CancerRisk

end Englib

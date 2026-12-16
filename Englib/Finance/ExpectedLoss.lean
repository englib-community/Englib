/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.ExpectedLoss.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Expected credit loss

A loan with the probability of default `PD`, the loss given default `LGD` and the exposure at
default `EAD` has the expected loss `PD · LGD · EAD`. A riskier borrower never has a smaller
expected loss.

## Main definitions

* `ExpectedLoss.loss`.

## Main statements

* `ExpectedLoss.loss_mono`: **a higher probability of default, a larger expected loss**.

## Implementation notes

One loan, one horizon; the probability, the loss given default and the exposure come from the
lender's models, and the capital a regulator asks for is a separate rule.

## Tags

credit risk, expected loss, probability of default

## Summary

- Contents: expected loss of a loan
- Results: **a higher probability of default, a larger expected loss**

## Field

ANZSRC 2020 `350204`
-/

@[expose] public section

namespace Englib

namespace ExpectedLoss

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Expected loss: probability of default `pd`, loss given default `lgd`, exposure `ead`. -/
def loss (pd lgd ead : K) : K := pd * lgd * ead

/-- The checker's `lossQ` (over `ℚ`, in `Defs`) is `loss`. -/
theorem lossQ_eq (pd lgd ead : ℚ) :
    lossQ pd lgd ead = loss pd lgd ead := rfl

/-- **A higher probability of default, a larger expected loss.** -/
theorem loss_mono {pd pd' lgd ead : K} (h0 : 0 ≤ lgd * ead) (h : pd ≤ pd') :
    loss pd lgd ead ≤ loss pd' lgd ead := by
  unfold loss
  nlinarith

end ExpectedLoss

end Englib

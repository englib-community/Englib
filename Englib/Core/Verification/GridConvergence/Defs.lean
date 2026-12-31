/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Grid convergence index (solution verification): definitions

The definitions of `Englib.Core.Verification.GridConvergence` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Verification

namespace GridConvergence

/-- Factor of safety when the observed order agrees with the formal order: `1.25` (rule
`"gci-v1"`; Roy, AIAA paper 2010-126, Table 1). -/
def fsAsymptotic : Rat := 5 / 4

/-- Factor of safety otherwise, and with two meshes: `3` (rule `"gci-v1"`; Roy, AIAA paper
2010-126, Table 1). -/
def fsOther : Rat := 3

/-- Agreement of the observed and formal orders: relative difference at most `0.1` (rule
`"gci-v1"`; Roy, AIAA paper 2010-126, Table 1). -/
def agreement : Rat := 1 / 10

/-- Smallest order used in the GCI when the orders disagree: `0.5` (rule `"gci-v1"`;
Oberkampf and Roy 2010, Table 8.1, where Roy's Table 1 has `0.1`). -/
def minOrder : Rat := 1 / 2

/-- Which line of the rule `"gci-v1"` applies, and which power `r ^ p` it uses, decided with
fractions: the orders agree; they do not and `p̂ ≥ p_f` (so `p = p_f`); `1/2 ≤ p̂ < p_f`
(so `p = p̂`, `r ^ p = R`); `p̂ < 1/2` (so `p = 1/2`, `r ^ p = √r`). -/
inductive Case where
  /-- `|p̂ − p_f| / p_f ≤ 0.1`. -/
  | agree
  /-- Disagree, `p̂ ≥ p_f`. -/
  | formal
  /-- Disagree, `1/2 ≤ p̂ < p_f`. -/
  | observed
  /-- `p̂ < 1/2`. -/
  | half
  deriving DecidableEq, Repr

/-- The case in words, for messages. -/
def Case.describe : Case → String
  | .agree => "observed and formal orders agree within 10%, p = p_f"
  | .formal => "orders disagree, observed above formal, p = p_f"
  | .observed => "orders disagree, p = observed order"
  | .half => "orders disagree, observed below 1/2, p = 1/2"

/-- The case of the rule, from `r`, `p_f` and `R`. -/
def caseOf (r : Rat) (pf : Nat) (R : Rat) : Case :=
  if r ^ (9 * pf) ≤ R ^ 10 ∧ R ^ 10 ≤ r ^ (11 * pf) then .agree
  else if r ^ pf ≤ R then .formal
  else if r ≤ R ^ 2 then .observed
  else .half

/-- The factor of safety of a case. -/
def Case.fs : Case → Rat
  | .agree => fsAsymptotic
  | _ => fsOther

end GridConvergence

end Verification

end Englib

namespace Englib

namespace Verification

namespace GridConvergence

/-- The check with two meshes: `r > 1`, `p_f ≥ 1`, `U ≥ 0` and `3 |f₂ − f₁| ≤ U (r ^ p_f − 1)`.
Over `Rat`, the model's `TwoCheck` (`TwoCheckQ_eq`). -/
def TwoCheckQ (r : Rat) (pf : Nat) (f₁ f₂ U : Rat) : Prop :=
  1 < r ∧ 0 < pf ∧ 0 ≤ U ∧ fsOther * (f₂ - f₁).abs ≤ U * (r ^ pf - 1)

instance (r : Rat) (pf : Nat) (f₁ f₂ U : Rat) : Decidable (TwoCheckQ r pf f₁ f₂ U) := by
  unfold TwoCheckQ; infer_instance

/-- The ratio `R = (f₃ − f₂) / (f₂ − f₁)`. Over `Rat`, the model's `ratio` (`ratioQ_eq`);
written by hand. -/
def ratioQ (f₁ f₂ f₃ : Rat) : Rat := (f₃ - f₂) / (f₂ - f₁)

/-- That `U` is at least the GCI, for a case. Over `Rat`, the model's `Case.Bound`
(`Case.BoundQ_eq`); written by hand. -/
def Case.BoundQ (c : Case) (r : Rat) (pf : Nat) (R Δ U : Rat) : Prop :=
  match c with
  | .agree | .formal => c.fs * Δ.abs ≤ U * (r ^ pf - 1)
  | .observed => c.fs * Δ.abs ≤ U * (R - 1)
  | .half => (U + c.fs * Δ.abs) ^ 2 ≤ U ^ 2 * r

instance (c : Case) (r : Rat) (pf : Nat) (R Δ U : Rat) : Decidable (c.BoundQ r pf R Δ U) := by
  cases c <;> unfold Case.BoundQ <;> infer_instance

/-- The check with three meshes. Over `Rat`, the model's `Check` (`CheckQ_eq`); written by
hand. -/
def CheckQ (r : Rat) (pf : Nat) (f₁ f₂ f₃ U : Rat) : Prop :=
  1 < r ∧ 0 < pf ∧ f₂ ≠ f₁ ∧ 0 < ratioQ f₁ f₂ f₃ ∧ 0 ≤ U ∧
    (caseOf r pf (ratioQ f₁ f₂ f₃)).BoundQ r pf (ratioQ f₁ f₂ f₃) (f₂ - f₁) U

instance (r : Rat) (pf : Nat) (f₁ f₂ f₃ U : Rat) : Decidable (CheckQ r pf f₁ f₂ f₃ U) := by
  unfold CheckQ; infer_instance

end GridConvergence

end Verification

end Englib

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Float.Error
public import Englib.Core.Float.Error

/-!
# Floating-point error bound certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFloatErrorBound.sum`, `.dot`, `.horner`: every run of the algorithm in the
  format is within the claimed bound of the exact result.
-/

@[expose] public section

open Englib.Float

namespace Englib.Cert.VerifiedFloatErrorBound

variable (V : VerifiedFloatErrorBound)

/-- **A sum**: every floating-point sum of the terms, in any order and grouping, each addition
rounded in the format, is within the claimed bound of the exact sum. -/
theorem sum {ts : List ℚ} (h : V.algo = .sum ts) {y : ℚ} (hy : TSum V.F ts y) :
    |y - ts.sum| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (sumErrUp_spec e hy).trans V.hle

/-- **A dot product**: every floating-point dot product of `a` and `b` (each product rounded or
fused, the sum in any order and grouping) is within the claimed bound of `Σ aᵢ bᵢ`. -/
theorem dot {a b : List ℚ} (h : V.algo = .dot a b) {y : ℚ}
    (hy : RSum V.F (List.zipWith (· * ·) a b) y) :
    |y - (List.zipWith (· * ·) a b).sum| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (dotErrUp_spec e hy).trans V.hle

/-- **Horner's rule**: every evaluation of the polynomial by Horner's rule in the format, with
or without fused multiply-add, is within the claimed bound of its exact value. -/
theorem horner {as : List ℚ} {x : ℚ} (h : V.algo = .horner as x) {y : ℚ}
    (hy : Horner V.F x as y) : |y - hornerEval x as| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (hornerErrUp_spec e hy).trans V.hle

end Englib.Cert.VerifiedFloatErrorBound

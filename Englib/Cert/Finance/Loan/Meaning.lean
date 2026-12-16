/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.Loan
public import Englib.Finance.Loan

/-!
# Loan certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLoan.repaid`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **After the last payment nothing is owed.** -/
theorem VerifiedLoan.repaid (V : VerifiedLoan) : Loan.balance V.L V.r V.a V.n ≤ 0 := by
  have h_V_ok := V.ok
  simp only [Englib.Loan.paymentQ_eq] at h_V_ok
  obtain ⟨hr, hn, ha⟩ := h_V_ok
  have hq : 1 < (1 + V.r) ^ V.n := one_lt_pow₀ (by linarith) hn.ne'
  have h0 := Loan.balance_payment V.L hr.ne' (sub_ne_zero.mpr hq.ne')
  rw [Loan.balance_eq _ _ hr.ne'] at h0 ⊢
  have hf : 0 ≤ ((1 + V.r) ^ V.n - 1) / V.r := div_nonneg (by linarith) hr.le
  rw [mul_div_assoc] at h0 ⊢
  nlinarith [mul_le_mul_of_nonneg_right ha hf]

end Englib.Cert

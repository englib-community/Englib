/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.Quantities
public import Englib.Building.Quantities

/-!
# Bill certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBill.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Any quantities and prices up to the largest ones stay in the budget.** -/
theorem VerifiedBill.within (V : VerifiedBill) {q p : Fin V.n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 ≤ p i) (hQ : ∀ i, q i ≤ V.data.quantity i) (hP : ∀ i, p i ≤ V.data.price i) :
    Quantities.cost q p ≤ V.data.budget :=
  Quantities.Bill.ok (V.data.CheckQ_eq ▸ V.ok) hq hp hQ hP

end Englib.Cert

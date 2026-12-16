/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.Endowment
public import Englib.Finance.Endowment

/-!
# Endowment spending certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEndowment.keeps`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The fund keeps its value after any number of years**, from any positive start. -/
theorem VerifiedEndowment.keeps (V : VerifiedEndowment) {W : ℚ} (hW : 0 ≤ W) (n : ℕ) :
    W ≤ Nat.iterate (fun x => Endowment.next x V.g V.s) n W := by
  rw [Endowment.after]
  exact le_mul_of_one_le_right hW (one_le_pow₀ V.ok)

end Englib.Cert

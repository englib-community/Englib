/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.ForwardRate
public import Englib.Finance.Parity

/-!
# Forward exchange rate certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedForwardRate.parity`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The parity forward rate is in the range, and at it investing abroad gives the same as at
home.** -/
theorem VerifiedForwardRate.parity (V : VerifiedForwardRate) :
    V.lo ≤ Parity.forward V.S V.i V.j ∧ Parity.forward V.S V.i V.j ≤ V.hi ∧
      Parity.abroad V.S V.j (Parity.forward V.S V.i V.j) = 1 + V.i :=
  ⟨V.ok.2.2.1, V.ok.2.2.2, Parity.abroad_forward V.ok.1.ne' V.ok.2.1.ne'⟩

end Englib.Cert

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Arithmetic
public import Englib.Electronics.ArithAdder

/-!
# Logic-arithmetic certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLogicArithmetic.holds`.
* `Cert.VerifiedLogicArithmetic.holds_exactly`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The netlist computes the formula**: for every input and state, and any values on the
nets that obey every gate, `M` divides `left side − right side` (with `M = 0`: the two sides
are equal). -/
theorem VerifiedLogicArithmetic.holds (V : VerifiedLogicArithmetic) {x st w : ℕ → Bool}
    (hw : V.C.Consistent x st w) :
    (V.M : ℤ) ∣ (V.lhs.map (Netlist.Arith.Term.val w)).sum -
      (V.rhs.map (Netlist.Arith.Term.val w)).sum :=
  Netlist.Arith.arith2_sound V.ok hw

/-- **Exactly, when the values cannot reach the modulus**: if `exactOk` passes (the two sides
always differ by less than `M`), the formula holds exactly, not only modulo `M`. -/
theorem VerifiedLogicArithmetic.holds_exactly (V : VerifiedLogicArithmetic)
    (he : Netlist.Arith.exactOk V.lhs V.rhs V.M = true) {x st w : ℕ → Bool}
    (hw : V.C.Consistent x st w) :
    (V.lhs.map (Netlist.Arith.Term.val w)).sum = (V.rhs.map (Netlist.Arith.Term.val w)).sum :=
  Netlist.Arith.exact_of_dvd he (V.holds hw)

end Englib.Cert

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Testability
public import Englib.Practice.Testability

/-!
# Testability certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTestability.seen`.
* `Cert.VerifiedTestability.told_apart`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every fault is seen by some test.** -/
theorem VerifiedTestability.seen (V : VerifiedTestability) (f : Fin V.n) :
    ∃ (k : ℕ) (s : Array (Fin V.n)), V.data.tests[k]? = some s ∧ f ∈ s :=
  Testability.Table.seen V.ok f

/-- **When `apart` holds, every two faults are told apart: some test sees one and not the
other.** -/
theorem VerifiedTestability.told_apart (V : VerifiedTestability) {a : Apart V.data}
    (_ : V.apart = some a) {f g : Fin V.n} (hfg : f ≠ g) :
    ∃ k, ¬ (V.data.Sees k f ↔ V.data.Sees k g) :=
  Testability.Table.told_apart (Testability.Table.apartCheck_of_apartB a.ok) hfg

end Englib.Cert

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.McDc
public import Englib.Practice.McDc

/-!
# MC/DC certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMcDc.effect`.
* `Cert.VerifiedMcDc.values`.
* `Cert.VerifiedMcDc.outcomes`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The two tests of a condition differ in it alone, and the outcome differs.** -/
theorem VerifiedMcDc.effect (V : VerifiedMcDc) (c : Fin V.n) :
    (∀ d, d ≠ c → V.data.test (V.data.pair c).1 d = V.data.test (V.data.pair c).2 d) ∧
    V.data.test (V.data.pair c).1 c ≠ V.data.test (V.data.pair c).2 c ∧
    V.data.decision.eval (V.data.test (V.data.pair c).1) ≠
      V.data.decision.eval (V.data.test (V.data.pair c).2) :=
  McDc.Suite.effect (V.data.check_iff.1 V.ok) c

/-- **Every condition takes both values in the tests.** -/
theorem VerifiedMcDc.values (V : VerifiedMcDc) (c : Fin V.n) :
    (∃ k, V.data.test k c = true) ∧ ∃ k, V.data.test k c = false :=
  McDc.Suite.both_values (V.data.check_iff.1 V.ok) c

/-- **The decision takes both outcomes in the tests.** -/
theorem VerifiedMcDc.outcomes (V : VerifiedMcDc) (c : Fin V.n) :
    (∃ k, V.data.decision.eval (V.data.test k) = true) ∧
      ∃ k, V.data.decision.eval (V.data.test k) = false :=
  McDc.Suite.both_outcomes (V.data.check_iff.1 V.ok) c

end Englib.Cert

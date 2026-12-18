/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Compost
public import Englib.EnvironmentalBiotech.Compost
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Compost certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCompost.in_range`.
* `Cert.VerifiedCompost.balance`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedCompost.ok' (V : VerifiedCompost) :
    0 < ∑ i, V.m i * V.n i ∧ V.lo ≤ Compost.ratio V.m V.c V.n ∧
      Compost.ratio V.m V.c V.n ≤ V.hi := by
  simpa only [Compost.ratioQ_eq, Fin.sum_ofFn] using V.ok

/-- **The ratio lies between `low` and `high`.** -/
theorem VerifiedCompost.in_range (V : VerifiedCompost) :
    V.lo ≤ Compost.ratio V.m V.c V.n ∧ Compost.ratio V.m V.c V.n ≤ V.hi :=
  V.ok'.2

/-- The balance against the highest ratio is not positive. -/
theorem VerifiedCompost.balance (V : VerifiedCompost) :
    ∑ i, V.m i * (V.c i - V.hi * V.n i) ≤ 0 :=
  (Compost.le_iff V.ok'.1).1 V.ok'.2.2

end Englib.Cert

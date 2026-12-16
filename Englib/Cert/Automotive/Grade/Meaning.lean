/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Grade
public import Englib.Automotive.Grade

/-!
# Grade certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedGrade.climbs`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The grade is at most `F / (m g) − f`.** -/
theorem VerifiedGrade.climbs (V : VerifiedGrade) : V.s ≤ V.F / (V.m * V.g) - V.f :=
  (Grade.climbs_iff V.ok.1).1 V.ok.2

end Englib.Cert

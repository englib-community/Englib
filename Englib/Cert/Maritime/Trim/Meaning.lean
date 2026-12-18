/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.Trim
public import Englib.Core.Elementary.RatAbs
public import Englib.Maritime.Trim

/-!
# Trim certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTrim.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The trim changes by at most the amount claimed.** -/
theorem VerifiedTrim.within (V : VerifiedTrim) : |Trim.change V.w V.d V.mct| ≤ V.t :=
  (Trim.within_iff V.hmct).2 (by
    have h := V.ok
    simpa only [Rat.abs_eq_abs, Fin.sum_ofFn] using h)

end Englib.Cert

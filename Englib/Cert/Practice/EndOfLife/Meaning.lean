/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.EndOfLife
public import Englib.Practice.EndOfLife

/-!
# End-of-life certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEndOfLife.target_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The share that counts is at least the target.** -/
theorem VerifiedEndOfLife.target_le (V : VerifiedEndOfLife) :
    V.target ≤ EndOfLife.share V.mass V.counts :=
  EndOfLife.target_le V.ok

end Englib.Cert

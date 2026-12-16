/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.Nyquist
public import Englib.Communications.Nyquist

/-!
# Bit rate certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedNyquist.fits`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The bit rate fits**, with `k` bits per symbol or any more. -/
theorem VerifiedNyquist.fits (V : VerifiedNyquist) {m : ℕ} (hm : V.k ≤ m) :
    V.R ≤ Nyquist.rate V.B m :=
  V.ok.trans (Nyquist.rate_mono V.hB hm)

end Englib.Cert

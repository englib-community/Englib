/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.QuantiseError
public import Englib.Communications.Signal.Digital

/-!
# Quantisation error certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedQuantiseError.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every sample is within the tolerance claimed.** -/
theorem VerifiedQuantiseError.within (V : VerifiedQuantiseError) (x : ℚ) :
    |x - Digital.quantise V.s x| ≤ V.tol :=
  (Digital.abs_sub_quantise_le V.ok.1 x).trans V.ok.2

end Englib.Cert

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.PassageTime
public import Englib.Maritime.Passage

/-!
# Passage time certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPassageTime.on_time`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The ship arrives within the time claimed**, at this speed and any higher one. -/
theorem VerifiedPassageTime.on_time (V : VerifiedPassageTime) {w : ℚ} (h : V.v ≤ w) :
    Passage.time V.d w V.c ≤ V.T :=
  (Passage.time_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2.2

end Englib.Cert

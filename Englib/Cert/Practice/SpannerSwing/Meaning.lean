/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.SpannerSwing
public import Englib.Practice.SpannerSwing

/-!
# Spanner-swing certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpannerSwing.room`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every spanner can swing without touching any obstacle.** -/
theorem VerifiedSpannerSwing.room (V : VerifiedSpannerSwing) : SpannerSwing.Clear V.sw V.obs := by
  obtain ⟨_, _, _, _, _, _, h⟩ := V.ok
  exact SpannerSwing.clear_of_checkB h

end Englib.Cert

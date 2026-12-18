/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.Echo
public import Englib.Biomedical.Imaging

/-!
# Ultrasound echo certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEcho.echo_le`.
* `Cert.VerifiedEcho.pass_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **At most the share claimed is sent back.** -/
theorem VerifiedEcho.echo_le (V : VerifiedEcho) : Imaging.echo V.y V.z ≤ V.e := V.ok.2.2

/-- **At least the rest passes.** -/
theorem VerifiedEcho.pass_ge (V : VerifiedEcho) : 1 - V.e ≤ Imaging.pass V.y V.z := by
  have h := Imaging.echo_add_pass (K := ℚ) (y := V.y) (z := V.z) (by linarith [V.ok.1, V.ok.2.1])
  linarith [V.echo_le]

end Englib.Cert

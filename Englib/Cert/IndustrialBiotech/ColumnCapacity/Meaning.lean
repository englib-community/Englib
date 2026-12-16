/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.ColumnCapacity
public import Englib.IndustrialBiotech.ColumnCapacity

/-!
# Chromatography column capacity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedColumnCapacity.binds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The column binds the product of one cycle**, and so does any larger column. -/
theorem VerifiedColumnCapacity.binds (V : VerifiedColumnCapacity) {Vc' : ℚ} (h : V.Vc ≤ Vc') :
    V.m ≤ ColumnCapacity.load V.f V.q Vc' :=
  V.ok.2.trans (ColumnCapacity.load_mono V.ok.1 h)

end Englib.Cert

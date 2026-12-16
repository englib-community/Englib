/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.OperatingRange
public import Englib.Practice.OperatingRange
public import Std.Data.HashMap.Basic

/-!
# Operating-range certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedOperatingRange.fit`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **For each pair checked, every value the zone reaches is within the part's rating.** -/
theorem VerifiedOperatingRange.fit (V : VerifiedOperatingRange)
    {p : String × String × OperatingRange.Range × OperatingRange.Range} (hp : p ∈ V.pairs)
    {x : ℚ} (hx : p.2.2.2.Mem x) : p.2.2.1.Mem x := (V.ok p hp).mem hx

end Englib.Cert

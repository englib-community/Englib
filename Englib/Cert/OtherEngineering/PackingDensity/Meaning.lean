/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.PackingDensity
public import Englib.OtherEngineering.Packing

/-!
# Packing density certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPackingDensity.bulk_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The bulk density is in the range, never above the solid density, and the void ratio is at
most the claim**; porosity and void ratio describe the same packing. -/
theorem VerifiedPackingDensity.bulk_mem (V : VerifiedPackingDensity) :
    V.lo ≤ Packing.bulk V.rs V.n ∧ Packing.bulk V.rs V.n ≤ min V.hi V.rs ∧
      Packing.voidRatio V.n ≤ V.emax ∧
      Packing.voidRatio V.n / (1 + Packing.voidRatio V.n) = V.n := by
  obtain ⟨hs, hn, h1, hlo, hhi, he⟩ := V.ok
  exact ⟨hlo, le_min hhi (Packing.bulk_le hs hn), he, Packing.porosity_eq h1.ne⟩

end Englib.Cert

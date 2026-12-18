/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.LatticeMatch
public import Englib.Core.Elementary.RatAbs
public import Englib.Materials.Vegard

/-!
# Lattice match certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLatticeMatch.matches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The alloy matches the substrate within the tolerance**, and its lattice constant lies between
those of the two compounds. -/
theorem VerifiedLatticeMatch.matches (V : VerifiedLatticeMatch) (h : V.aA ≤ V.aB) :
    |Vegard.lattice V.aA V.aB V.x - V.a| ≤ V.tol ∧
      V.aA ≤ Vegard.lattice V.aA V.aB V.x ∧ Vegard.lattice V.aA V.aB V.x ≤ V.aB :=
  ⟨by simpa only [Vegard.latticeQ_eq, Rat.abs_eq_abs] using V.ok.2.2,
    Vegard.lattice_mem h V.ok.1 V.ok.2.1⟩

end Englib.Cert

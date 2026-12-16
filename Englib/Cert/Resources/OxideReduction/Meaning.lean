/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.OxideReduction
public import Englib.Resources.Ellingham

/-!
# Oxide reduction certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedOxideReduction.runs`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The reaction can run** at this temperature and any higher one. -/
theorem VerifiedOxideReduction.runs (V : VerifiedOxideReduction) {T' : ℚ} (h : V.T ≤ T') :
    Ellingham.gibbs V.dH V.dS T' ≤ 0 :=
  (Ellingham.runs_iff V.ok.1).2 (((Ellingham.runs_iff V.ok.1).1 V.ok.2).trans h)

end Englib.Cert

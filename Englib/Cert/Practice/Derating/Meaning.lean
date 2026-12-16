/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Derating
public import Englib.Practice.Derating
public import Englib.Electronics.Components

/-!
# Derating certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDerating.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every part's load is within its derated rating, and so within its rating.** -/
theorem VerifiedDerating.within (V : VerifiedDerating) (i : Fin V.n) :
    (V.parts i).load ≤ (V.parts i).factor * (V.parts i).rating ∧
      (V.parts i).load ≤ (V.parts i).rating :=
  ⟨(V.ok i).2.2.2, Derating.Part.load_le_rating (V.ok i)⟩

end Englib.Cert

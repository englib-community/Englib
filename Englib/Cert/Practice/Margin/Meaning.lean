/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Margin
public import Englib.Practice.Margin

/-!
# Capacity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCapacity.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every utilization is at most 1 and every margin is not negative.** -/
theorem VerifiedCapacity.within (V : VerifiedCapacity) (i : Fin V.n) :
    Margin.utilization (V.C i) (V.D i) ≤ 1 ∧ 0 ≤ Margin.margin (V.C i) (V.D i) :=
  ⟨(Margin.utilization_le_one_iff (V.ok i).1).2 (V.ok i).2.2,
    (Margin.margin_nonneg_iff (V.ok i).2.1).2 (V.ok i).2.2⟩

end Englib.Cert

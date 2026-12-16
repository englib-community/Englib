/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.LogicLevels
public import Englib.Electronics.LogicLevels

/-!
# Logic-level certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLogicLevels.reads`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every link is read right, with the margin, and never overdriven.** -/
theorem VerifiedLogicLevels.reads (V : VerifiedLogicLevels) (i : Fin V.n) {v : ℚ} :
    ((V.outs i).voh ≤ v → (V.ins i).vih + V.margin ≤ v) ∧
      (v ≤ (V.outs i).vol → v + V.margin ≤ (V.ins i).vil) ∧
      (v ≤ (V.outs i).top → v ≤ (V.ins i).vmax) :=
  ⟨LogicLevels.reads_high (V.ok i), LogicLevels.reads_low (V.ok i),
    LogicLevels.no_overvoltage (V.ok i)⟩

end Englib.Cert

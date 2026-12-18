/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.KEff
public import Englib.Resources.Nuclear.KEff

/-!
# Multiplication factor certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedKEff.mem_Icc`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.Nuclear

namespace Englib.Cert

/-- Every real non-negative mode has its `k` in the bracket. -/
theorem VerifiedKEff.mem_Icc (V : VerifiedKEff) {k : ℝ} {φ : Fin V.n → ℝ}
    (h : IsMode (fun i j => (V.M i j : ℝ)) (fun i j => (V.F i j : ℝ)) k φ) :
    (V.lo : ℝ) ≤ k ∧ k ≤ V.hi :=
  h.mem_Icc_real (ImportanceBoundQ_eq _ _ _ _ _ ▸ V.ok)

end Englib.Cert

/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Seismic.Storeys
public import Englib.Civil.Seismic.Storeys

/-!
# Storey certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStoreys.storey`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **No storey is overloaded nor drifts too much.** -/
theorem VerifiedStoreys.storey (V : VerifiedStoreys) {f d : ℕ → ℝ}
    (hf : Seismic.Balanced V.data.floors (fun i => (V.data.force i : ℝ)) f)
    (hd : ∀ i < V.data.floors, f i = V.data.stiffness i * d i) {i : ℕ} (hi : i < V.data.floors) :
    |f i| ≤ V.data.strength i ∧ |d i| ≤ V.data.drift i := by
  have h_V_ok := V.ok
  simp only [Englib.Seismic.Building.CheckQ_eq] at h_V_ok
  exact Seismic.Building.ok h_V_ok hf hd hi

end Englib.Cert

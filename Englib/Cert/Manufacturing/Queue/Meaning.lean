/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.Queue
public import Englib.Manufacturing.Queue

/-!
# Queue certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedQueue.lost_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The share of customers lost is at most the limit.** -/
theorem VerifiedQueue.lost_le (V : VerifiedQueue) {l m : ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ l)
    (hl : l ≤ V.data.arrive) (hm : (V.data.serve : ℝ) ≤ m)
    (hp : Queue.IsSteady l m V.data.places p) : p V.data.places ≤ V.data.lost := by
  have h_V_ok := V.ok
  simp only [Englib.Queue.Line.CheckQ_eq] at h_V_ok
  exact Queue.Line.lost_le h_V_ok h0 hl hm hp

end Englib.Cert
